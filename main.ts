// Two-phase Rubik's Cube solver (HTM) for make.fun rubiks-cube-solver-01-run-20261206.
// Written from scratch: cubie model + Kociemba-style coordinates derived in code from the
// problem's move definitions; phase-1 IDA* enumeration with phase-2 IDA* per candidate,
// four views (identity, inverse cube, two axis conjugations), node-count budgets only
// (deterministic: no clock, no randomness). Every adopted solution is replay-verified.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const CI = { U: 0, R: 1, F: 2, D: 3, L: 4, B: 5 };

// Cubie numbering: corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
// Facelet positions per cubie position, as (face, n) with n=1..9 row-major from outside (spec net).
const CFN = [
  [[0,9],[1,1],[2,3]], [[0,7],[2,1],[4,3]], [[0,1],[4,1],[5,3]], [[0,3],[5,1],[1,3]],
  [[3,3],[2,9],[1,7]], [[3,1],[4,9],[2,7]], [[3,7],[5,9],[4,7]], [[3,9],[1,9],[5,7]],
];
const EFN = [
  [[0,6],[1,2]], [[0,8],[2,2]], [[0,4],[4,2]], [[0,2],[5,2]],
  [[3,6],[1,8]], [[3,2],[2,8]], [[3,4],[4,8]], [[3,8],[5,8]],
  [[2,6],[1,4]], [[2,4],[4,6]], [[5,6],[4,4]], [[5,4],[1,6]],
];
const CF = CFN.map((c) => c.map(([f, n]) => 9 * f + n - 1));
const EF = EFN.map((e) => e.map(([f, n]) => 9 * f + n - 1));
const CCOLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six quarter turns as cubie permutations (new[to] = old[from], from = cp[to]) and orientation deltas.
const BCP = [
  [3,0,1,2,4,5,6,7], [4,1,2,0,7,5,6,3], [1,5,2,3,0,4,6,7],
  [0,1,2,3,5,6,7,4], [0,2,6,3,4,1,5,7], [0,1,3,7,4,5,2,6],
];
const BCO = [
  [0,0,0,0,0,0,0,0], [2,0,0,1,1,0,0,2], [1,2,0,0,2,1,0,0],
  [0,0,0,0,0,0,0,0], [0,1,2,0,0,2,1,0], [0,0,1,2,0,0,2,1],
];
const BEP = [
  [3,0,1,2,4,5,6,7,8,9,10,11], [8,1,2,3,11,5,6,7,4,9,10,0], [0,9,2,3,4,8,6,7,1,5,10,11],
  [0,1,2,3,5,6,7,4,8,9,10,11], [0,1,10,3,4,5,9,7,8,2,6,11], [0,1,2,11,4,5,6,10,8,9,3,7],
];
const BEO = [
  [0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0], [0,1,0,0,0,1,0,0,1,1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,1,0,0,0,1,0,0,1,1],
];

// 18 move cubies, flat: MCP[m*8+to] etc. Move m = face*3 + power (0 quarter, 1 half, 2 counter-quarter).
const MCP = new Uint8Array(18 * 8), MCO = new Uint8Array(18 * 8);
const MEP = new Uint8Array(18 * 12), MEO = new Uint8Array(18 * 12);
const FACE = new Uint8Array(18), AXIS = new Uint8Array(18);
for (let m = 0; m < 18; m++) { FACE[m] = (m / 3) | 0; AXIS[m] = FACE[m] % 3; }
function applyBasicToArrays(cp, co, ep, eo, f, ncp, nco, nep, neo) {
  for (let to = 0; to < 8; to++) { const fr = BCP[f][to]; ncp[to] = cp[fr]; nco[to] = (co[fr] + BCO[f][to]) % 3; }
  for (let to = 0; to < 12; to++) { const fr = BEP[f][to]; nep[to] = ep[fr]; neo[to] = (eo[fr] + BEO[f][to]) & 1; }
}
{
  const cp = new Uint8Array(8), co = new Uint8Array(8), ep = new Uint8Array(12), eo = new Uint8Array(12);
  const ncp = new Uint8Array(8), nco = new Uint8Array(8), nep = new Uint8Array(12), neo = new Uint8Array(12);
  for (let f = 0; f < 6; f++) {
    for (let i = 0; i < 8; i++) { cp[i] = i; co[i] = 0; }
    for (let i = 0; i < 12; i++) { ep[i] = i; eo[i] = 0; }
    for (let p = 0; p < 3; p++) {
      applyBasicToArrays(cp, co, ep, eo, f, ncp, nco, nep, neo);
      cp.set(ncp); co.set(nco); ep.set(nep); eo.set(neo);
      const m = f * 3 + p;
      MCP.set(cp, m * 8); MCO.set(co, m * 8); MEP.set(ep, m * 12); MEO.set(eo, m * 12);
    }
  }
}
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const P2FACE = P2.map((m) => FACE[m]);
const P2AXIS = P2.map((m) => AXIS[m]);

function newCubie() {
  return { cp: new Uint8Array(8), co: new Uint8Array(8), ep: new Uint8Array(12), eo: new Uint8Array(12) };
}
function solvedCubie() {
  const c = newCubie();
  for (let i = 0; i < 8; i++) c.cp[i] = i;
  for (let i = 0; i < 12; i++) c.ep[i] = i;
  return c;
}
function cloneCubie(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
function applyMove(c, m) {
  const ncp = new Uint8Array(8), nco = new Uint8Array(8), nep = new Uint8Array(12), neo = new Uint8Array(12);
  const mb8 = m * 8, mb12 = m * 12;
  for (let to = 0; to < 8; to++) { const fr = MCP[mb8 + to]; ncp[to] = c.cp[fr]; nco[to] = (c.co[fr] + MCO[mb8 + to]) % 3; }
  for (let to = 0; to < 12; to++) { const fr = MEP[mb12 + to]; nep[to] = c.ep[fr]; neo[to] = (c.eo[fr] + MEO[mb12 + to]) & 1; }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  return c;
}
function applyMoves(c0, moves) {
  const c = cloneCubie(c0);
  for (let i = 0; i < moves.length; i++) applyMove(c, moves[i]);
  return c;
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function replayOk(c0, moves) { return isSolved(applyMoves(c0, moves)); }

const cornerByTriple = new Map(CCOLOR.map((s, i) => [s, i]));
const edgeByPair = new Map(ECOLOR.map((s, i) => [s, i]));
function permParity(p, n) {
  let inv = 0;
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (p[j] < p[i]) inv++;
  return inv & 1;
}
function parseCube(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  for (let f = 0; f < 6; f++) if (s[9 * f + 4] !== FACES[f]) return null;
  const c = newCubie();
  const seenC = new Uint8Array(8), seenE = new Uint8Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = -1;
    for (let n = 0; n < 3; n++) { const ch = s[CF[i][n]]; if (ch === 'U' || ch === 'D') { ori = n; break; } }
    if (ori < 0) return null;
    const triple = s[CF[i][ori]] + s[CF[i][(ori + 1) % 3]] + s[CF[i][(ori + 2) % 3]];
    const j = cornerByTriple.get(triple);
    if (j === undefined || seenC[j]) return null;
    seenC[j] = 1; c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = edgeByPair.get(a + b), o = 0;
    if (j === undefined) { j = edgeByPair.get(b + a); o = 1; }
    if (j === undefined || seenE[j]) return null;
    seenE[j] = 1; c.ep[i] = j; c.eo[i] = o;
  }
  let sumCo = 0, sumEo = 0;
  for (let i = 0; i < 8; i++) sumCo += c.co[i];
  for (let i = 0; i < 12; i++) sumEo += c.eo[i];
  if (sumCo % 3 !== 0 || (sumEo & 1) !== 0) return null;
  if (permParity(c.cp, 8) !== permParity(c.ep, 12)) return null;
  return c;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) out[9 * f + 4] = FACES[f];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = CCOLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) & 1]] = ECOLOR[c.ep[i]][n];
  return out.join('');
}
function inverseCubie(c) {
  const inv = newCubie();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}
function invMove(m) { const p = m % 3; return ((m / 3) | 0) * 3 + (p === 1 ? 1 : p === 0 ? 2 : 0); }

// Merge same-face moves (also across commuting opposite-face moves) until stable.
function simplify(movesIn) {
  let mv = movesIn.slice();
  let changed = true;
  while (changed) {
    changed = false;
    outer: for (let i = 0; i < mv.length; i++) {
      for (let j = i + 1; j < mv.length; j++) {
        if (FACE[mv[j]] === FACE[mv[i]]) {
          const q = ((mv[i] % 3) + 1 + (mv[j] % 3) + 1) % 4;
          const head = mv.slice(0, i), mid = mv.slice(i + 1, j), tail = mv.slice(j + 1);
          mv = q === 0 ? head.concat(mid, tail) : head.concat([FACE[mv[i]] * 3 + (q - 1)], mid, tail);
          changed = true;
          break outer;
        }
        if (AXIS[mv[j]] !== AXIS[mv[i]]) break;
      }
    }
  }
  return mv;
}

// ---- coordinates ----
const CNK = [];
for (let n = 0; n <= 12; n++) { CNK.push(new Array(13).fill(0)); CNK[n][0] = 1; if (n > 0) CNK[n][n] = 1; }
for (let n = 1; n <= 12; n++) for (let k = 1; k < n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
function cnk(n, k) { return (k < 0 || k > n || n < 0) ? 0 : CNK[n][k]; }
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function sliceOf(ep) {
  let a = -1, b = -1, c = -1, d = -1;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { if (a < 0) a = i; else if (b < 0) b = i; else if (c < 0) c = i; else d = i; }
  return cnk(a, 1) + cnk(b, 2) + cnk(c, 3) + cnk(d, 4);
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function rankPerm(p, n) {
  let r = 0;
  for (let i = 0; i < n; i++) { let cnt = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++; r += cnt * FACT[n - 1 - i]; }
  return r;
}
function unrankPerm(r, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const idx = (r / f) | 0; r %= f; out[i] = avail.splice(idx, 1)[0]; }
  return out;
}
function cornerPermOf(cp) { return rankPerm(cp, 8); }
function udPermOf(ep) { return rankPerm(ep, 8); } // valid in subgroup: ep[0..7] permutes 0..7
function slicePermOf(ep) { return rankPerm([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4); }
function sliceOrderOf(ep) {
  const vals = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) vals.push(ep[i] - 8);
  return rankPerm(vals, 4);
}

// ---- move + pruning tables ----
let twistMove, flipMove, sliceMove, cornerMove, udMove, slicePermMove;
let prST, prSF, prTF, prCS, prUS;
let cornerMove18, distCP, ssMove, distSS;
let GS = 0;
function bfsPrune(sizeA, sizeB, moveA, moveB, nMoves, goalA, goalB) {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  const start = goalA * sizeB + goalB;
  dist[start] = 0; queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const nd = dist[cur] + 1;
    const ab = a * nMoves, bb = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ni = moveA[ab + m] * sizeB + moveB[bb + m];
      if (dist[ni] === 255) { dist[ni] = nd; queue[tail++] = ni; }
    }
  }
  return dist;
}
function buildTables() {
  GS = sliceOf(solvedCubie().ep);
  // slice position sets by rank
  const slicePos = new Array(495);
  for (let d = 3; d < 12; d++) for (let c = 2; c < d; c++) for (let b = 1; b < c; b++) for (let a = 0; a < b; a++) {
    slicePos[cnk(a, 1) + cnk(b, 2) + cnk(c, 3) + cnk(d, 4)] = [a, b, c, d];
  }
  twistMove = new Uint16Array(2187 * 18);
  {
    const co = new Uint8Array(8), nco = new Uint8Array(8);
    for (let t = 0; t < 2187; t++) {
      let x = t, sum = 0;
      for (let i = 6; i >= 0; i--) { co[i] = x % 3; x = (x / 3) | 0; sum += co[i]; }
      co[7] = (3 - (sum % 3)) % 3;
      for (let m = 0; m < 18; m++) {
        const mb = m * 8;
        for (let to = 0; to < 8; to++) nco[to] = (co[MCP[mb + to]] + MCO[mb + to]) % 3;
        twistMove[t * 18 + m] = twistOf(nco);
      }
    }
  }
  flipMove = new Uint16Array(2048 * 18);
  {
    const eo = new Uint8Array(12), neo = new Uint8Array(12);
    for (let f = 0; f < 2048; f++) {
      let x = f, sum = 0;
      for (let i = 10; i >= 0; i--) { eo[i] = x & 1; x >>= 1; sum += eo[i]; }
      eo[11] = sum & 1;
      for (let m = 0; m < 18; m++) {
        const mb = m * 12;
        for (let to = 0; to < 12; to++) neo[to] = (eo[MEP[mb + to]] + MEO[mb + to]) & 1;
        flipMove[f * 18 + m] = flipOf(neo);
      }
    }
  }
  sliceMove = new Uint16Array(495 * 18);
  {
    const ep = new Uint8Array(12), nep = new Uint8Array(12);
    for (let s = 0; s < 495; s++) {
      const pos = slicePos[s];
      let u = 0;
      for (let i = 0; i < 12; i++) ep[i] = 255;
      for (let k = 0; k < 4; k++) ep[pos[k]] = 8 + k;
      for (let i = 0; i < 12; i++) if (ep[i] === 255) ep[i] = u++;
      for (let m = 0; m < 18; m++) {
        const mb = m * 12;
        for (let to = 0; to < 12; to++) nep[to] = ep[MEP[mb + to]];
        sliceMove[s * 18 + m] = sliceOf(nep);
      }
    }
  }
  cornerMove = new Uint16Array(40320 * 10);
  udMove = new Uint16Array(40320 * 10);
  slicePermMove = new Uint8Array(24 * 10);
  {
    const p = new Array(8), np = new Array(8);
    const ep = new Uint8Array(12), nep = new Uint8Array(12);
    for (let c = 0; c < 40320; c++) {
      unrankPerm(c, 8, p);
      for (let pi = 0; pi < 10; pi++) {
        const mb = P2[pi] * 8;
        for (let to = 0; to < 8; to++) np[to] = p[MCP[mb + to]];
        cornerMove[c * 10 + pi] = rankPerm(np, 8);
      }
      for (let i = 0; i < 8; i++) ep[i] = p[i];
      for (let i = 8; i < 12; i++) ep[i] = i;
      for (let pi = 0; pi < 10; pi++) {
        const mb = P2[pi] * 12;
        for (let to = 0; to < 12; to++) nep[to] = ep[MEP[mb + to]];
        udMove[c * 10 + pi] = rankPerm(nep, 8);
      }
    }
    const q = new Array(4);
    for (let c = 0; c < 24; c++) {
      unrankPerm(c, 4, q);
      for (let i = 0; i < 8; i++) ep[i] = i;
      for (let k = 0; k < 4; k++) ep[8 + k] = 8 + q[k];
      for (let pi = 0; pi < 10; pi++) {
        const mb = P2[pi] * 12;
        for (let to = 0; to < 12; to++) nep[to] = ep[MEP[mb + to]];
        slicePermMove[c * 10 + pi] = slicePermOf(nep);
      }
    }
  }
  prST = bfsPrune(495, 2187, sliceMove, twistMove, 18, GS, 0);
  prSF = bfsPrune(495, 2048, sliceMove, flipMove, 18, GS, 0);
  prTF = bfsPrune(2187, 2048, twistMove, flipMove, 18, 0, 0);
  prCS = bfsPrune(40320, 24, cornerMove, slicePermMove, 10, 0, 0);
  prUS = bfsPrune(40320, 24, udMove, slicePermMove, 10, 0, 0);
  buildMitm();
  // Full-metric projection lower bounds for total length (valid during phase 1):
  // corner-permutation distance, and (slice positions x slice-edge order) distance.
  cornerMove18 = new Uint16Array(40320 * 18);
  {
    const p = new Array(8), np = new Array(8);
    for (let c = 0; c < 40320; c++) {
      unrankPerm(c, 8, p);
      for (let m = 0; m < 18; m++) {
        const mb = m * 8;
        for (let to = 0; to < 8; to++) np[to] = p[MCP[mb + to]];
        cornerMove18[c * 18 + m] = rankPerm(np, 8);
      }
    }
  }
  distCP = bfsPrune(40320, 1, cornerMove18, new Uint16Array(18), 18, 0, 0);
  ssMove = new Uint16Array(495 * 24 * 18);
  {
    const ep = new Uint8Array(12), nep = new Uint8Array(12);
    const q = new Array(4);
    for (let sIdx = 0; sIdx < 495; sIdx++) {
      const pos = slicePos[sIdx];
      for (let o = 0; o < 24; o++) {
        unrankPerm(o, 4, q);
        let u = 0;
        for (let i = 0; i < 12; i++) ep[i] = 255;
        for (let k = 0; k < 4; k++) ep[pos[k]] = 8 + q[k];
        for (let i = 0; i < 12; i++) if (ep[i] === 255) ep[i] = u++;
        const base = (sIdx * 24 + o) * 18;
        for (let m = 0; m < 18; m++) {
          const mb = m * 12;
          for (let to = 0; to < 12; to++) nep[to] = ep[MEP[mb + to]];
          ssMove[base + m] = sliceOf(nep) * 24 + sliceOrderOf(nep);
        }
      }
    }
  }
  distSS = bfsPrune(495 * 24, 1, ssMove, new Uint16Array(18), 18, GS * 24, 0);
}
function h1(t, f, s) {
  const a = prST[s * 2187 + t], b = prSF[s * 2048 + f], c = prTF[t * 2048 + f];
  const m = a > b ? a : b;
  return m > c ? m : c;
}
function h2(c, u, sp) {
  const a = prCS[c * 24 + sp], b = prUS[u * 24 + sp];
  return a > b ? a : b;
}

// Phase-2 exact shell (meet-in-the-middle): BFS from solved to depth MITM_DEPTH over
// (cornerPerm, udEdgePerm, slicePerm). A hit gives the exact phase-2 distance and a
// first solving move; a miss proves distance >= MITM_DEPTH + 1.
const MITM_DEPTH = 7;
const MITM_SIZE = 1 << 22;
const mitmKey = new Uint32Array(MITM_SIZE).fill(0xFFFFFFFF);
const mitmVal = new Uint16Array(MITM_SIZE);
const P2INV = [2, 1, 0, 5, 4, 3, 6, 7, 8, 9];
function mitmHash(c, u, sp) {
  return (Math.imul(c, 2654435761) ^ Math.imul(u, 40503) ^ Math.imul(sp + 1, 0x9e3779b1)) & (MITM_SIZE - 1);
}
function mitmLookup(c, u, sp) {
  const key32 = c * 40320 + u;
  let idx = mitmHash(c, u, sp);
  for (;;) {
    const k = mitmKey[idx];
    if (k === 0xFFFFFFFF) return -1;
    if (k === key32 && (mitmVal[idx] >> 7) === sp) return mitmVal[idx] & 127;
    idx = (idx + 1) & (MITM_SIZE - 1);
  }
}
function buildMitm() {
  const qc = [0], qu = [0], qsp = [0], qd = [0];
  let head = 0;
  {
    const idx = mitmHash(0, 0, 0);
    mitmKey[idx] = 0; mitmVal[idx] = 0;
  }
  while (head < qc.length) {
    const c = qc[head], u = qu[head], sp = qsp[head], d = qd[head];
    head++;
    if (d >= MITM_DEPTH) continue;
    const cb = c * 10, ub = u * 10, sb = sp * 10;
    for (let pi = 0; pi < 10; pi++) {
      const nc = cornerMove[cb + pi], nu = udMove[ub + pi], nsp = slicePermMove[sb + pi];
      const key32 = nc * 40320 + nu;
      let idx = mitmHash(nc, nu, nsp);
      let exists = false;
      for (;;) {
        const k = mitmKey[idx];
        if (k === 0xFFFFFFFF) break;
        if (k === key32 && (mitmVal[idx] >> 7) === nsp) { exists = true; break; }
        idx = (idx + 1) & (MITM_SIZE - 1);
      }
      if (exists) continue;
      mitmKey[idx] = key32;
      mitmVal[idx] = nsp * 128 + (d + 1) * 16 + P2INV[pi];
      qc.push(nc); qu.push(nu); qsp.push(nsp); qd.push(d + 1);
    }
  }
}
function mitmPath(c, u, sp) {
  const res = [];
  let guard = 0;
  while (!(c === 0 && u === 0 && sp === 0)) {
    const e = mitmLookup(c, u, sp);
    if (e < 0 || guard++ > MITM_DEPTH + 2) return null;
    const pi = e & 15;
    res.push(P2[pi]);
    c = cornerMove[c * 10 + pi]; u = udMove[u * 10 + pi]; sp = slicePermMove[sp * 10 + pi];
  }
  return res;
}
// Phase-2 transposition table: states proven unsolvable within `rem` moves this call.
const TT_SIZE = 1 << 21;
const ttKey = new Uint32Array(TT_SIZE).fill(0xFFFFFFFF);
const ttVal = new Uint16Array(TT_SIZE);
const ttEpoch = new Int32Array(TT_SIZE);
let ttCurEpoch = 0;
function ttHash(c, u, sp) {
  return (Math.imul(c, 2246822519) ^ Math.imul(u, 3266489917) ^ Math.imul(sp + 1, 668265263)) & (TT_SIZE - 1);
}
function ttPrune(c, u, sp, prevFace, rem) {
  const key32 = c * 40320 + u;
  const pf1 = prevFace + 1;
  let idx = ttHash(c, u, sp);
  for (;;) {
    if (ttEpoch[idx] !== ttCurEpoch) return false;
    if (ttKey[idx] === key32 && (ttVal[idx] >> 9) === sp && ((ttVal[idx] >> 6) & 7) === pf1) return (ttVal[idx] & 63) >= rem;
    idx = (idx + 1) & (TT_SIZE - 1);
  }
}
function ttStore(c, u, sp, prevFace, rem) {
  const key32 = c * 40320 + u;
  const pf1 = prevFace + 1;
  let idx = ttHash(c, u, sp);
  for (;;) {
    if (ttEpoch[idx] !== ttCurEpoch) {
      ttEpoch[idx] = ttCurEpoch; ttKey[idx] = key32; ttVal[idx] = sp * 512 + pf1 * 64 + rem;
      return;
    }
    if (ttKey[idx] === key32 && (ttVal[idx] >> 9) === sp && ((ttVal[idx] >> 6) & 7) === pf1) {
      if ((ttVal[idx] & 63) < rem) ttVal[idx] = sp * 512 + pf1 * 64 + rem;
      return;
    }
    idx = (idx + 1) & (TT_SIZE - 1);
  }
}

// ---- axis conjugation via facelet geometry (x=R, y=U, z=F) ----
function faceletGeom(face, n) {
  const r = ((n / 3) | 0) - 1, c = (n % 3) - 1;
  switch (face) {
    case 0: return [[c, 1, r], [0, 1, 0]];
    case 1: return [[1, -r, -c], [1, 0, 0]];
    case 2: return [[c, -r, 1], [0, 0, 1]];
    case 3: return [[c, -1, -r], [0, -1, 0]];
    case 4: return [[-1, -r, c], [-1, 0, 0]];
    default: return [[-c, -r, -1], [0, 0, -1]];
  }
}
let permFB, fmapFB, invFFB, permRL, fmapRL, invFRL;
function buildConjugations() {
  const geom = [], key2idx = new Map();
  for (let f = 0; f < 6; f++) for (let n = 0; n < 9; n++) {
    const g = faceletGeom(f, n);
    geom.push(g);
    key2idx.set(g[0].join(',') + '|' + g[1].join(','), f * 9 + n);
  }
  function make(rot) {
    const perm = new Array(54);
    for (let i = 0; i < 54; i++) {
      const g = geom[i];
      perm[i] = key2idx.get(rot(g[0]).join(',') + '|' + rot(g[1]).join(','));
    }
    const fmap = new Array(6);
    for (let f = 0; f < 6; f++) {
      const nn = rot(faceletGeom(f, 4)[1]).join(',');
      for (let f2 = 0; f2 < 6; f2++) if (faceletGeom(f2, 4)[1].join(',') === nn) fmap[f] = f2;
    }
    const invF = new Array(6);
    for (let f = 0; f < 6; f++) invF[fmap[f]] = f;
    return { perm, fmap, invF };
  }
  const fb = make(([x, y, z]) => [x, -z, y]);   // FB view: U->F, F->D, D->B, B->U
  permFB = fb.perm; fmapFB = fb.fmap; invFFB = fb.invF;
  const rl = make(([x, y, z]) => [-y, x, z]);   // RL view: U->L, L->D, D->R, R->U
  permRL = rl.perm; fmapRL = rl.fmap; invFRL = rl.invF;
}
function conjugateFacelets(s, perm, fmap) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = FACES[fmap[CI[s[i]]]];
  return out.join('');
}

// ---- search ----
const BUDGET = { tag: 'budget' };
const ord2Pi = new Uint8Array(64 * 10), ord2H = new Uint8Array(64 * 10);
const ord2C = new Uint16Array(64 * 10), ord2U = new Uint16Array(64 * 10), ord2S = new Uint8Array(64 * 10);
function phase2Solve(c0, u0, sp0, limit, ctx) {
  if (c0 === 0 && u0 === 0 && sp0 === 0) return [];
  const rootHit = mitmLookup(c0, u0, sp0);
  if (rootHit >= 0) {
    const d = rootHit >> 4;
    return d <= limit ? mitmPath(c0, u0, sp0) : null;
  }
  if (limit < MITM_DEPTH + 1) return null;
  ttCurEpoch++;
  const stack = [];
  let found = null;
  function dfs(g, c, u, sp, prevFace, bound) {
    if (++ctx.n > ctx.cap) throw BUDGET;
    if (c === 0 && u === 0 && sp === 0) { found = stack.slice(); return true; }
    const hit = mitmLookup(c, u, sp);
    if (hit >= 0) {
      const d = hit >> 4;
      if (g + d > bound) return false;
      const suffix = mitmPath(c, u, sp);
      if (suffix === null) return false;
      found = stack.concat(suffix);
      return true;
    }
    if (g + MITM_DEPTH + 1 > bound) return false;
    if (g >= bound) return false;
    const rem = bound - g;
    if (ttPrune(c, u, sp, prevFace, rem)) return false;
    const cb = c * 10, ub = u * 10, sb = sp * 10;
    const base = g * 10;
    let cnt = 0;
    for (let pi = 0; pi < 10; pi++) {
      const fc = P2FACE[pi];
      if (fc === prevFace) continue;
      if (prevFace >= 0 && P2AXIS[pi] === AXIS[prevFace * 3] && fc < prevFace) continue;
      const nc = cornerMove[cb + pi], nu = udMove[ub + pi], nsp = slicePermMove[sb + pi];
      const hh = h2(nc, nu, nsp);
      if (g + 1 + hh > bound) continue;
      const slot = base + cnt++;
      ord2Pi[slot] = pi; ord2H[slot] = hh; ord2C[slot] = nc; ord2U[slot] = nu; ord2S[slot] = nsp;
    }
    for (let i = 1; i < cnt; i++) {
      const s0 = base + i;
      const pi0 = ord2Pi[s0], h0 = ord2H[s0], c0v = ord2C[s0], u0v = ord2U[s0], sp0v = ord2S[s0];
      let j = i - 1;
      while (j >= 0) {
        const sj = base + j;
        if (ord2H[sj] < h0 || (ord2H[sj] === h0 && ord2Pi[sj] < pi0)) break;
        const sj1 = sj + 1;
        ord2Pi[sj1] = ord2Pi[sj]; ord2H[sj1] = ord2H[sj]; ord2C[sj1] = ord2C[sj]; ord2U[sj1] = ord2U[sj]; ord2S[sj1] = ord2S[sj];
        j--;
      }
      const sw = base + j + 1;
      ord2Pi[sw] = pi0; ord2H[sw] = h0; ord2C[sw] = c0v; ord2U[sw] = u0v; ord2S[sw] = sp0v;
    }
    for (let i = 0; i < cnt; i++) {
      const slot = base + i;
      const pi = ord2Pi[slot];
      stack.push(P2[pi]);
      if (dfs(g + 1, ord2C[slot], ord2U[slot], ord2S[slot], P2FACE[pi], bound)) return true;
      stack.pop();
    }
    ttStore(c, u, sp, prevFace, rem);
    return false;
  }
  const start = Math.max(h2(c0, u0, sp0), MITM_DEPTH + 1);
  for (let bound = start; bound <= limit; bound++) {
    if (dfs(0, c0, u0, sp0, -1, bound)) return found;
  }
  return null;
}
const ord1M = new Uint8Array(64 * 18), ord1H = new Uint8Array(64 * 18);
const ord1T = new Uint16Array(64 * 18), ord1F = new Uint16Array(64 * 18), ord1S = new Uint16Array(64 * 18);
const ord1CP = new Uint16Array(64 * 18), ord1SS = new Uint16Array(64 * 18);
function phase1Children(g, t, f, s, prevFace, bound, cpCoord, ssCoord, totalBound) {
  const tb = t * 18, fb = f * 18, sb = s * 18;
  const cpb = cpCoord * 18, ssb = ssCoord * 18;
  const base = g * 18;
  let cnt = 0;
  for (let m = 0; m < 18; m++) {
    const fc = FACE[m];
    if (fc === prevFace) continue;
    if (prevFace >= 0 && AXIS[m] === AXIS[prevFace * 3] && fc < prevFace) continue;
    const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
    const hh = h1(nt, nf, ns);
    if (g + 1 + hh > bound) continue;
    const ncp = cornerMove18[cpb + m], nss = ssMove[ssb + m];
    const lb = distCP[ncp] > distSS[nss] ? distCP[ncp] : distSS[nss];
    if (g + 1 + lb > totalBound) continue;
    const slot = base + cnt++;
    ord1M[slot] = m; ord1H[slot] = hh; ord1T[slot] = nt; ord1F[slot] = nf; ord1S[slot] = ns;
    ord1CP[slot] = ncp; ord1SS[slot] = nss;
  }
  return cnt;
}
function phase1First(cubie, ctx) {
  const t0 = twistOf(cubie.co), f0 = flipOf(cubie.eo), s0 = sliceOf(cubie.ep);
  const cp0 = cornerPermOf(cubie.cp), ss0 = s0 * 24 + sliceOrderOf(cubie.ep);
  const stack = [];
  let found = null;
  function dfs(g, t, f, s, prevFace, bound, cpCoord, ssCoord) {
    if (++ctx.n > ctx.cap) throw BUDGET;
    if (t === 0 && f === 0 && s === GS) { found = stack.slice(); return true; }
    if (g >= bound) return false;
    const cnt = phase1Children(g, t, f, s, prevFace, bound, cpCoord, ssCoord, 1000000);
    const base = g * 18;
    for (let i = 0; i < cnt; i++) {
      const slot = base + i;
      const m = ord1M[slot];
      stack.push(m);
      if (dfs(g + 1, ord1T[slot], ord1F[slot], ord1S[slot], FACE[m], bound, ord1CP[slot], ord1SS[slot])) return true;
      stack.pop();
    }
    return false;
  }
  for (let bound = h1(t0, f0, s0); bound <= 24; bound++) {
    if (dfs(0, t0, f0, s0, -1, bound, cp0, ss0)) return found;
  }
  return null;
}
function solveView(cubie, ctx) {
  if (isSolved(cubie)) return [];
  const p1 = phase1First(cubie, ctx);
  if (p1 === null) return null;
  const after = applyMoves(cubie, p1);
  const p2 = phase2Solve(cornerPermOf(after.cp), udPermOf(after.ep), slicePermOf(after.ep), 40, ctx);
  if (p2 === null) return null;
  const sol = simplify(p1.concat(p2));
  return replayOk(cubie, sol) ? sol : null;
}
// Enumerate phase-1 solutions by increasing length; improve cubeBest via mapped-back solutions.
// state.d1 persists across calls so a later call resumes at the next unfinished level.
// Phase-1 enumeration by increasing length (iterative DFS). Children are pruned by
// the phase-1 bound and by full-metric projection lower bounds on total length
// (corner-permutation and slice-order distances). Candidates at each level are
// processed in chunks ordered by phase-2 lower bound. Processed phase-2 states
// persist in state.seen; state.d1 resumes at the next unfinished level.
function improveView(viewCubie, back, origCubie, cubeBest, onImprove, ctx, state) {
  if (state.done) return;
  if (state.seen === undefined) state.seen = new Set();
  const t0 = twistOf(viewCubie.co), f0 = flipOf(viewCubie.eo), s0 = sliceOf(viewCubie.ep);
  const cp0 = cornerPermOf(viewCubie.cp), ss0 = s0 * 24 + sliceOrderOf(viewCubie.ep);
  if (state.d1 === undefined) state.d1 = h1(t0, f0, s0);
  const stack = [];
  const pending = [];
  const pendingKeys = new Set();
  function processPending(d1) {
    if (pending.length === 0) return;
    pending.sort((x, y) => {
      if (x.h !== y.h) return x.h - y.h;
      const a = x.moves, b = y.moves;
      for (let i = 0; i < a.length && i < b.length; i++) if (a[i] !== b[i]) return a[i] - b[i];
      return a.length - b.length;
    });
    for (const cand of pending) {
      if (cubeBest.len <= 14) break;
      if (d1 + cand.h > cubeBest.len + 1) { state.seen.add(cand.key); continue; }
      const p2 = phase2Solve(cand.c8, cand.u8, cand.sp, cubeBest.len - d1 + 1, ctx);
      state.seen.add(cand.key);
      if (p2 === null) continue;
      const full = simplify(back(simplify(cand.moves.concat(p2))));
      if (full.length < cubeBest.len && replayOk(origCubie, full)) {
        cubeBest.len = full.length;
        cubeBest.moves = full;
        onImprove();
      }
    }
    pending.length = 0;
    pendingKeys.clear();
  }
  function collectCandidate(d1) {
    const after = applyMoves(viewCubie, stack);
    const c8 = cornerPermOf(after.cp), u8 = udPermOf(after.ep), sp = slicePermOf(after.ep);
    const key = (c8 * 40320 + u8) * 24 + sp;
    if (state.seen.has(key) || pendingKeys.has(key)) return;
    const hh = h2(c8, u8, sp);
    if (d1 + hh > cubeBest.len + 1) { state.seen.add(key); return; }
    pendingKeys.add(key);
    pending.push({ moves: stack.slice(), c8, u8, sp, h: hh, key });
    if (pending.length >= 5000) processPending(d1);
  }
  const frT = new Int32Array(64), frF = new Int32Array(64), frS = new Int32Array(64);
  const frPF = new Int32Array(64), frCP = new Int32Array(64), frSS = new Int32Array(64);
  const frNext = new Int32Array(64), frCnt = new Int32Array(64);
  function enumerateLevel(d1) {
    let depth = 0;
    frT[0] = t0; frF[0] = f0; frS[0] = s0; frPF[0] = -1; frCP[0] = cp0; frSS[0] = ss0;
    frNext[0] = 0; frCnt[0] = -1;
    stack.length = 0;
    while (depth >= 0) {
      if (frCnt[depth] < 0) {
        if (++ctx.n > ctx.cap) throw BUDGET;
        const t = frT[depth], f = frF[depth], s = frS[depth];
        if (t === 0 && f === 0 && s === GS) {
          if (depth === d1) collectCandidate(d1);
          frCnt[depth] = 0;
        } else if (depth >= d1 || cubeBest.len <= 14) {
          frCnt[depth] = 0;
        } else {
          frCnt[depth] = phase1Children(depth, t, f, s, frPF[depth], d1, frCP[depth], frSS[depth], cubeBest.len);
          frNext[depth] = 0;
        }
      }
      if (frNext[depth] < frCnt[depth]) {
        const slot = depth * 18 + frNext[depth]++;
        const m = ord1M[slot];
        stack.push(m);
        depth++;
        frT[depth] = ord1T[slot]; frF[depth] = ord1F[slot]; frS[depth] = ord1S[slot];
        frPF[depth] = FACE[m]; frCP[depth] = ord1CP[slot]; frSS[depth] = ord1SS[slot];
        frNext[depth] = 0; frCnt[depth] = -1;
      } else {
        if (depth > 0) stack.pop();
        depth--;
      }
    }
  }
  while (state.d1 < cubeBest.len && cubeBest.len > 14) {
    const d1 = state.d1;
    enumerateLevel(d1);
    processPending(d1);
    state.d1 = d1 + 1;
  }
  if (cubeBest.len <= 14 || state.d1 >= cubeBest.len) state.done = true;
}

const STAGE_CAP = 2000000;
const IMPROVE_BUDGET = 30000000;

function moveName(m) { return FACES[FACE[m]] + ['', '2', "'"][m % 3]; }

function main() {
  buildTables();
  buildConjugations();
  const inDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inDir).sort();
  const cubes = [];
  function writeCube(cube) {
    mkdirSync(join(outDir, cube.id), { recursive: true });
    const text = cube.best.moves && cube.best.moves.length ? cube.best.moves.map(moveName).join(' ') + '\n' : '\n';
    writeFileSync(join(outDir, cube.id, 'solution.txt'), text);
  }
  for (const id of ids) {
    const cube = { id, cubie: null, best: { len: Infinity, moves: null }, views: [], viewLen: [Infinity, Infinity, Infinity, Infinity, Infinity, Infinity], states: [{}, {}, {}, {}, {}, {}] };
    cubes.push(cube);
    try {
      const raw = readFileSync(join(inDir, id, 'cube.txt'), 'utf8').trim();
      cube.cubie = parseCube(raw);
      if (cube.cubie === null) { writeCube(cube); continue; }
      const C = cube.cubie;
      const facelets = toFacelets(C);
      const conjFB = parseCube(conjugateFacelets(facelets, permFB, fmapFB));
      const conjRL = parseCube(conjugateFacelets(facelets, permRL, fmapRL));
      const invBack = (mv) => { const r = []; for (let i = mv.length - 1; i >= 0; i--) r.push(invMove(mv[i])); return r; };
      cube.views = [
        { cubie: C, back: (mv) => mv.slice() },
        { cubie: inverseCubie(C), back: invBack },
        { cubie: conjFB, back: (mv) => mv.map((m) => invFFB[FACE[m]] * 3 + (m % 3)) },
        { cubie: conjRL, back: (mv) => mv.map((m) => invFRL[FACE[m]] * 3 + (m % 3)) },
        { cubie: conjFB === null ? null : inverseCubie(conjFB), back: (mv) => invBack(mv).map((m) => invFFB[FACE[m]] * 3 + (m % 3)) },
        { cubie: conjRL === null ? null : inverseCubie(conjRL), back: (mv) => invBack(mv).map((m) => invFRL[FACE[m]] * 3 + (m % 3)) },
      ];
      // Stage A: identity view safe solution first (budget ladder until solved).
      let sol = null;
      for (const cap of [STAGE_CAP, 8000000, 32000000]) {
        try { sol = solveView(C, { n: 0, cap }); } catch (e) { if (e !== BUDGET) throw e; }
        if (sol !== null) break;
      }
      if (sol !== null) { cube.best.len = sol.length; cube.best.moves = sol; cube.viewLen[0] = sol.length; }
    } catch (e) {
      // keep fallback (empty answer) for this cube; others continue
    }
    writeCube(cube);
  }
  // Shallow pass: stage-A solution in each remaining view.
  for (const cube of cubes) {
    if (cube.cubie === null) continue;
    for (let v = 1; v < 6; v++) {
      const view = cube.views[v];
      if (!view || view.cubie === null) continue;
      try {
        const ctx = { n: 0, cap: STAGE_CAP };
        const sol = solveView(view.cubie, ctx);
        if (sol === null) continue;
        const cand = simplify(view.back(sol));
        if (replayOk(cube.cubie, cand)) {
          cube.viewLen[v] = cand.length;
          if (cand.length < cube.best.len) { cube.best.len = cand.length; cube.best.moves = cand; writeCube(cube); }
        }
      } catch (e) { /* view skipped on budget/error; safe solution stands */ }
    }
  }
  // Deep pass: node budget allocated by (bestLen - 13)^2 + 4 weight; top-2 views per cube.
  const active = cubes.filter((c) => c.cubie !== null && c.best.moves !== null && c.best.len > 14);
  let totalWeight = 0;
  const weights = new Map();
  for (const cube of active) {
    const d = cube.best.len - 13;
    const w = d * d + 4;
    weights.set(cube, w);
    totalWeight += w;
  }
  const order = active.slice().sort((a, b) => (b.best.len - a.best.len) || (a.id < b.id ? -1 : 1));
  function topViews(cube) {
    const idx = [0, 1, 2, 3, 4, 5].filter((v) => cube.views[v] && cube.views[v].cubie !== null);
    idx.sort((x, y) => (cube.viewLen[x] - cube.viewLen[y]) || (x - y));
    return idx.slice(0, 3);
  }
  let usedTotal = 0;
  const alloc = new Map();
  for (const cube of order) {
    alloc.set(cube, Math.floor(IMPROVE_BUDGET * weights.get(cube) / totalWeight));
  }
  for (const cube of order) {
    const views = topViews(cube);
    let remaining = alloc.get(cube);
    for (let vi = 0; vi < views.length; vi++) {
      const v = views[vi];
      if (remaining <= 0 || cube.best.len <= 14) break;
      // Reserve shares for later views so the first view cannot starve them.
      const shares = [40, 35, 25];
      let shareSum = 0;
      for (let k = vi; k < views.length; k++) shareSum += shares[k];
      const cap = vi === views.length - 1 ? remaining : Math.floor(remaining * shares[vi] / shareSum);
      const ctx = { n: 0, cap };
      try {
        improveView(cube.views[v].cubie, cube.views[v].back, cube.cubie, cube.best, () => writeCube(cube), ctx, cube.states[v]);
      } catch (e) { if (e !== BUDGET) { /* keep best so far */ } }
      remaining -= ctx.n;
      usedTotal += ctx.n;
    }
  }
  // Second round with leftover nodes (enumeration finished early on some cubes).
  let leftover = IMPROVE_BUDGET - usedTotal;
  if (leftover > 0) {
    const still = order.filter((c) => c.best.len > 14);
    let wsum = 0;
    for (const cube of still) wsum += weights.get(cube);
    for (const cube of still) {
      if (leftover <= 0) break;
      let share = Math.floor(leftover * weights.get(cube) / wsum);
      if (share <= 0) continue;
      const views = topViews(cube);
      for (const v of views) {
        if (share <= 0 || cube.best.len <= 14) break;
        const cap = v === views[0] ? Math.ceil(share / 2) : share;
        const ctx = { n: 0, cap };
        try {
          improveView(cube.views[v].cubie, cube.views[v].back, cube.cubie, cube.best, () => writeCube(cube), ctx, cube.states[v]);
        } catch (e) { if (e !== BUDGET) { /* keep best so far */ } }
        share -= ctx.n;
      }
    }
  }
  for (const cube of cubes) writeCube(cube);
}
main();
