/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

// Reusable scratch buffers (no answers cached across cases; only typed-array scratch memory).
let scratchBits = new Uint32Array(262144); // 8M bits = 1 MB
let scratchV = new Int32Array(16384);
let scratchStepLo = new Int32Array(16384);
let scratchStepBase = new Int32Array(16384);

function ensureBits(wordsNeeded) {
  if (wordsNeeded > scratchBits.length) {
    let cap = scratchBits.length;
    while (cap < wordsNeeded) cap <<= 1;
    scratchBits = new Uint32Array(cap);
  }
}

function ensureStepArrays(maxD) {
  if (maxD + 2 > scratchStepLo.length) {
    let cap = scratchStepLo.length;
    while (cap < maxD + 2) cap <<= 1;
    scratchStepLo = new Int32Array(cap);
    scratchStepBase = new Int32Array(cap);
  }
}

/** Tokenize text into lines, each keeping its trailing '\n' (except possibly the last). */
function tokenize(text) {
  const len = text.length;
  if (len === 0) return [];
  const lines = [];
  let pos = 0;
  while (pos < len) {
    const nl = text.indexOf('\n', pos);
    if (nl === -1) {
      lines.push(text.slice(pos));
      break;
    }
    lines.push(text.slice(pos, nl + 1));
    pos = nl + 1;
  }
  return lines;
}

/** Format one line with its op and optional '%' if it lacks a trailing '\n'. */
function writeLine(out, opChar, line) {
  if (line.charCodeAt(line.length - 1) === 10) {
    out.push(opChar + line);
  } else {
    out.push(opChar + line + '\n%\n');
  }
}

/** Compute an exact upper bound U >= D using LIS of unique matching lines. */
function upperBound(oid, nid, oldLen, newLen, numIds) {
  const oldPosOf = new Int32Array(numIds).fill(-1);
  for (let i = 0; i < oldLen; i++) {
    const id = oid[i];
    oldPosOf[id] = oldPosOf[id] === -1 ? i : -2;
  }
  const newCount = new Int32Array(numIds);
  for (let j = 0; j < newLen; j++) newCount[nid[j]]++;

  const tails = [];
  const tailNode = [];
  const prevNode = [];
  const matchOld = [];
  const matchNew = [];

  for (let j = 0; j < newLen; j++) {
    const id = nid[j];
    if (newCount[id] === 1 && oldPosOf[id] >= 0) {
      const oi = oldPosOf[id];
      let lo = 0;
      let hi = tails.length;
      while (lo < hi) {
        const mid = (lo + hi) >>> 1;
        if (tails[mid] < oi) lo = mid + 1;
        else hi = mid;
      }
      tails[lo] = oi;
      const nodeIdx = matchOld.length;
      matchOld.push(oi);
      matchNew.push(j);
      prevNode.push(lo > 0 ? tailNode[lo - 1] : -1);
      tailNode[lo] = nodeIdx;
    }
  }

  const anchors = [];
  let cur = tailNode.length > 0 ? tailNode[tailNode.length - 1] : -1;
  while (cur !== -1) {
    anchors.push(matchOld[cur], matchNew[cur]);
    cur = prevNode[cur];
  }

  let U = 0;
  let po = 0;
  let pn = 0;
  for (let idx = anchors.length - 2; idx >= 0; idx -= 2) {
    const ao = anchors[idx];
    const an = anchors[idx + 1];
    let lo = po;
    let ln = pn;
    while (lo < ao && ln < an && oid[lo] === nid[ln]) {
      lo++;
      ln++;
    }
    let ro = ao;
    let rn = an;
    while (ro > lo && rn > ln && oid[ro - 1] === nid[rn - 1]) {
      ro--;
      rn--;
    }
    U += (ro - lo) + (rn - ln);
    po = ao + 1;
    pn = an + 1;
  }
  let lo = po;
  let ln = pn;
  let ro = oldLen;
  let rn = newLen;
  while (lo < ro && ln < rn && oid[lo] === nid[ln]) {
    lo++;
    ln++;
  }
  while (ro > lo && rn > ln && oid[ro - 1] === nid[rn - 1]) {
    ro--;
    rn--;
  }
  U += (ro - lo) + (rn - ln);
  return U;
}

/** Run Myers's greedy search on integerized middle slices [prefix..n-suffix) and [prefix..m-suffix). */
function editRuns(a, b, prefix, n, m, suffix) {
  const oldLen = n - suffix - prefix;
  const newLen = m - suffix - prefix;
  if (oldLen === 0 && newLen === 0) return [];
  if (oldLen === 0) return [INSERT, newLen];
  if (newLen === 0) return [DELETE, oldLen];

  const map = new Map();
  let nextId = 1;
  const oid = new Int32Array(oldLen + 1);
  for (let i = 0; i < oldLen; i++) {
    const s = a[prefix + i];
    let id = map.get(s);
    if (id === undefined) {
      id = nextId++;
      map.set(s, id);
    }
    oid[i] = id;
  }
  oid[oldLen] = -1;

  const nid = new Int32Array(newLen + 1);
  for (let i = 0; i < newLen; i++) {
    const s = b[prefix + i];
    let id = map.get(s);
    if (id === undefined) {
      id = nextId++;
      map.set(s, id);
    }
    nid[i] = id;
  }
  nid[newLen] = -2;

  const maxEdit = oldLen + newLen;
  const U = maxEdit > 256 ? upperBound(oid, nid, oldLen, newLen, nextId) : maxEdit;
  const targetK = oldLen - newLen;

  const vNeed = 2 * U + 5;
  if (vNeed > scratchV.length) {
    let cap = scratchV.length;
    while (cap < vNeed) cap <<= 1;
    scratchV = new Int32Array(cap);
  }
  const v = scratchV;
  const offset = U + 2;

  // d = 0
  let op0 = -1;
  let np0 = -1;
  while (oid[op0 + 1] === nid[np0 + 1]) {
    op0++;
    np0++;
  }
  if (op0 + 1 >= oldLen && np0 + 1 >= newLen) {
    return oldLen > 0 ? [KEEP, oldLen] : [];
  }
  v[offset] = op0;
  v[offset - 1] = -2;
  v[offset + 1] = -2;

  ensureStepArrays(U);
  // Worst-case bits across d=1..U is <= ((U + 1) * (U + 2)) / 2, and with U-pruning <= (U + 2)^2 / 4 + U.
  const maxWords = Math.ceil(((U + 2) * (U + 2)) / 128) + U + 4;
  ensureBits(maxWords);
  const bits = scratchBits;
  const stepLo = scratchStepLo;
  const stepBase = scratchStepBase;
  let wordIdx = 0;

  for (let d = 1; d <= U; d++) {
    v[offset - d - 1] = -2;
    v[offset + d + 1] = -2;

    const rem = U - d;
    let lo = targetK - rem;
    if (lo < -d) lo = -d;
    if (((lo ^ d) & 1) !== 0) lo++;

    let hi = targetK + rem;
    if (hi > d) hi = d;
    if (((hi ^ d) & 1) !== 0) hi--;

    stepLo[d] = lo;
    stepBase[d] = wordIdx;

    let word = 0;
    let bit = 0;

    for (let k = lo; k <= hi; k += 2) {
      const idx = offset + k;
      const rm = v[idx - 1];
      const ad = v[idx + 1];
      const cRm = rm !== -2 && rm + 1 < oldLen;
      const cAd = ad !== -2 && ad - k < newLen;

      if (!cRm && !cAd) {
        v[idx] = -2;
        if (++bit === 32) {
          bits[wordIdx++] = word;
          word = 0;
          bit = 0;
        }
        continue;
      }

      const bDel = cRm ? rm + 1 : -2;
      const bIns = cAd ? ad : -2;
      const isDel = bDel >= bIns;
      if (isDel) word |= 1 << bit;
      if (++bit === 32) {
        bits[wordIdx++] = word;
        word = 0;
        bit = 0;
      }

      let op = isDel ? bDel : bIns;
      let np = op - k;
      while (oid[op + 1] === nid[np + 1]) {
        op++;
        np++;
      }

      if (op + 1 >= oldLen && np + 1 >= newLen) {
        if (bit > 0) bits[wordIdx++] = word;

        // Backtrack d decisions using the 1-bit trace
        const ops = new Uint8Array(d);
        let curK = k;
        for (let step = d; step >= 1; step--) {
          const bitOffset = (curK - stepLo[step]) >> 1;
          const wIdx = stepBase[step] + (bitOffset >>> 5);
          const wasDel = (bits[wIdx] >>> (bitOffset & 31)) & 1;
          ops[step - 1] = wasDel ? DELETE : INSERT;
          curK = wasDel ? curK - 1 : curK + 1;
        }

        // Forward walk along ops to collect exact [kind, count, ...] runs
        const runs = [];
        let fo = -1;
        let fn = -1;
        for (let step = 0; step < d; step++) {
          let common = 0;
          while (oid[fo + 1] === nid[fn + 1]) {
            fo++;
            fn++;
            common++;
          }
          if (common > 0) {
            if (runs.length > 0 && runs[runs.length - 2] === KEEP) runs[runs.length - 1] += common;
            else runs.push(KEEP, common);
          }
          const kind = ops[step];
          if (kind === DELETE) fo++;
          else fn++;
          if (runs.length > 0 && runs[runs.length - 2] === kind) runs[runs.length - 1] += 1;
          else runs.push(kind, 1);
        }
        let tailCommon = 0;
        while (oid[fo + 1] === nid[fn + 1]) {
          fo++;
          fn++;
          tailCommon++;
        }
        if (tailCommon > 0) {
          if (runs.length > 0 && runs[runs.length - 2] === KEEP) runs[runs.length - 1] += tailCommon;
          else runs.push(KEEP, tailCommon);
        }
        return runs;
      }

      v[idx] = op;
    }

    if (bit > 0) bits[wordIdx++] = word;
  }

  throw new Error('makefun-diff: the search ended without reaching both ends');
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const midRuns = editRuns(a, b, prefix, n, m, suffix);

  // Build change runs: [o, p, dels, ins, ...]
  const changes = [];
  let o = prefix;
  let p = prefix;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < midRuns.length; i += 2) {
    const kind = midRuns[i];
    const count = midRuns[i + 1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    const len = changes.length;
    if (len === 0 || changes[len - 4] + changes[len - 2] !== o || changes[len - 3] + changes[len - 1] !== p) {
      changes.push(o, p, 0, 0);
    }
    const base = changes.length - 4;
    if (kind === DELETE) {
      changes[base + 2] += count;
      o += count;
      deleted += count;
    } else {
      changes[base + 3] += count;
      p += count;
      inserted += count;
    }
  }

  // Group changes into hunks: [startIdx, endIdxExclusive] in `changes` (stride 4).
  const hunkRanges = [];
  for (let i = 0; i < changes.length; i += 4) {
    const hLen = hunkRanges.length;
    if (hLen > 0) {
      const prevIdx = hunkRanges[hLen - 1] - 4;
      if (changes[i] - (changes[prevIdx] + changes[prevIdx + 2]) <= 2 * CONTEXT) {
        hunkRanges[hLen - 1] = i + 4;
        continue;
      }
    }
    hunkRanges.push(i, i + 4);
  }

  const numHunks = hunkRanges.length >> 1;
  const out = [`${FORMAT} old=${n} new=${m} hunks=${numHunks} deleted=${deleted} inserted=${inserted}\n`];

  for (let h = 0; h < hunkRanges.length; h += 2) {
    const startIdx = hunkRanges[h];
    const endIdx = hunkRanges[h + 1] - 4;
    const firstO = changes[startIdx];
    const firstP = changes[startIdx + 1];
    const lastO = changes[endIdx];
    const lastP = changes[endIdx + 1];
    const lastDels = changes[endIdx + 2];
    const lastIns = changes[endIdx + 3];

    const oldStart = Math.max(0, firstO - CONTEXT);
    const newStart = firstP - (firstO - oldStart);
    const after = Math.min(CONTEXT, n - (lastO + lastDels));
    const oldEnd = lastO + lastDels + after;
    const newEnd = lastP + lastIns + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);

    let at = oldStart;
    for (let c = startIdx; c <= endIdx; c += 4) {
      const co = changes[c];
      const cp = changes[c + 1];
      const cdels = changes[c + 2];
      const cins = changes[c + 3];
      for (; at < co; at++) writeLine(out, '=', a[at]);
      for (let i = 0; i < cdels; i++) writeLine(out, '-', a[co + i]);
      for (let i = 0; i < cins; i++) writeLine(out, '+', b[cp + i]);
      at = co + cdels;
    }
    for (; at < oldEnd; at++) writeLine(out, '=', a[at]);
  }

  return out.join('');
}
