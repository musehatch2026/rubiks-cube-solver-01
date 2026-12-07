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
let stMove = null, sfMove = null, maxDistCP = 0, maxDistSS = 0;
// Allowed phase-1 moves per prevFace+1 (index 0 = no prev face).
const ALLOWED = [];
for (let pf = -1; pf < 6; pf++) {
  const lst = [];
  for (let m = 0; m < 18; m++) {
    const fc = FACE[m];
    if (fc === pf) continue;
    if (pf >= 0 && AXIS[m] === AXIS[pf * 3] && fc < pf) continue;
    lst.push(m);
  }
  ALLOWED.push(new Uint8Array(lst));
}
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
  buildMitm1();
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
  for (let i = 0; i < distCP.length; i++) if (distCP[i] > maxDistCP) maxDistCP = distCP[i];
  for (let i = 0; i < distSS.length; i++) if (distSS[i] > maxDistSS) maxDistSS = distSS[i];
}
let minF = null, minT = null;
let m1Off = null, m1List = null, m1Head = null, m1Mtf = null, m1Bloom = null;
// Exact phase-1 distance via packed head (first 4 bucket entries inline in
// m1Head[tf*2..tf*2+1]) plus overflow scan in m1List for larger buckets.
function m1Exact(tf, s) {
  const hb = tf * 2;
  const w0 = m1Head[hb];
  const cnt = w0 >>> 24;
  if (cnt === 0) return 8;
  const e0 = w0 & 4095;
  if ((e0 >> 3) === s) return e0 & 7;
  if ((e0 >> 3) > s) return 8;
  if (cnt === 1) return 8;
  const e1 = (w0 >> 12) & 4095;
  if ((e1 >> 3) === s) return e1 & 7;
  if ((e1 >> 3) > s) return 8;
  if (cnt === 2) return 8;
  const w1 = m1Head[hb + 1];
  const e2 = w1 & 4095;
  if ((e2 >> 3) === s) return e2 & 7;
  if ((e2 >> 3) > s) return 8;
  if (cnt === 3) return 8;
  const e3 = (w1 >> 12) & 4095;
  if ((e3 >> 3) === s) return e3 & 7;
  if ((e3 >> 3) > s) return 8;
  if (cnt === 4) return 8;
  let i = m1Off[tf] + 4;
  const e = m1Off[tf + 1];
  for (; i < e; i++) {
    const v = m1List[i];
    const vs = v >> 3;
    if (vs === s) return v & 7;
    if (vs > s) break;
  }
  return 8;
}
function h1(t, f, s) {
  const a = minF[s * 2187 + t], b = minT[s * 2048 + f];
  const m = a > b ? a : b;
  const e = m1Exact(t * 2048 + f, s);
  return e > m ? e : m;
}
// Phase-1 exact distance shell: BFS in (twist, flip, slice) space to depth 7.
// Absent states have exact phase-1 distance >= 8, so 8 is an admissible bound.
// Builds minF/minT projections and (twist,flip)-bucketed exact lists.
const M1_SIZE = 1 << 25;
function m1Hash(key) {
  return (Math.imul(key, 2654435761) >>> 7) & (M1_SIZE - 1);
}
function buildMitm1() {
  minF = new Uint8Array(495 * 2187).fill(8);
  minT = new Uint8Array(495 * 2048).fill(8);
  const m1Key = new Uint32Array(M1_SIZE).fill(0xFFFFFFFF);
  function updMin(s, t, f, d) {
    const a = s * 2187 + t;
    if (d < minF[a]) minF[a] = d;
    const b = s * 2048 + f;
    if (d < minT[b]) minT[b] = d;
  }
  const rootKey = GS;
  m1Key[m1Hash(rootKey)] = rootKey;
  updMin(GS, 0, 0, 0);
  const queue = new Uint32Array(14000000);
  const levelStart = new Int32Array(9);
  queue[0] = rootKey;
  let head = 0, tail = 1;
  levelStart[0] = 0; levelStart[1] = 1;
  for (let depth = 0; depth < 7; depth++) {
    const levelEnd = tail;
    for (; head < levelEnd; head++) {
      const key0 = queue[head];
      const s = key0 % 495;
      const tf = (key0 / 495) | 0;
      const t = (tf / 2048) | 0;
      const f = tf % 2048;
      const tb = t * 18, fb = f * 18, sb = s * 18;
      for (let m = 0; m < 18; m++) {
        const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
        const key = (nt * 2048 + nf) * 495 + ns;
        let idx = m1Hash(key);
        for (;;) {
          const k = m1Key[idx];
          if (k === key) break;
          if (k === 0xFFFFFFFF) {
            m1Key[idx] = key;
            queue[tail++] = key;
            updMin(ns, nt, nf, depth + 1);
            break;
          }
          idx = (idx + 1) & (M1_SIZE - 1);
        }
      }
    }
    levelStart[depth + 2] = tail;
  }
  const ecount = tail;
  const NB = 2187 * 2048;
  m1Off = new Uint32Array(NB + 1);
  for (let i = 0; i < ecount; i++) m1Off[((queue[i] / 495) | 0) + 1]++;
  for (let i = 0; i < NB; i++) m1Off[i + 1] += m1Off[i];
  m1List = new Uint16Array(ecount);
  const cursor = new Uint32Array(NB);
  for (let i = 0; i < NB; i++) cursor[i] = m1Off[i];
  for (let d = 0; d <= 7; d++) {
    for (let i = levelStart[d]; i < levelStart[d + 1]; i++) {
      const key = queue[i];
      const tf = (key / 495) | 0;
      m1List[cursor[tf]++] = (key % 495) * 8 + d;
    }
  }
  for (let tf = 0; tf < NB; tf++) {
    const b = m1Off[tf], e = m1Off[tf + 1];
    for (let i = b + 1; i < e; i++) {
      const v = m1List[i];
      let j = i - 1;
      while (j >= b && m1List[j] > v) { m1List[j + 1] = m1List[j]; j--; }
      m1List[j + 1] = v;
    }
  }
  m1Head = new Uint32Array(NB * 2);
  m1Mtf = new Uint8Array(NB).fill(8);
  m1Bloom = new Uint32Array(NB);
  for (let tf = 0; tf < NB; tf++) {
    const b = m1Off[tf], e = m1Off[tf + 1];
    const cnt = e - b;
    if (cnt === 0) continue;
    let mn = 8, bloom = 0;
    for (let i = b; i < e; i++) {
      const v = m1List[i];
      const d = v & 7;
      if (d < mn) mn = d;
      const sv = (v >> 3) + 1;
      bloom |= 1 << ((Math.imul(sv, 2654435761) >>> 27) & 31);
      bloom |= 1 << ((Math.imul(sv, 2246822519) >>> 27) & 31);
    }
    m1Mtf[tf] = mn;
    m1Bloom[tf] = bloom;
    let w0 = cnt << 24;
    w0 |= m1List[b];
    if (cnt > 1) w0 |= m1List[b + 1] << 12;
    m1Head[tf * 2] = w0;
    if (cnt > 2) {
      let w1 = m1List[b + 2];
      if (cnt > 3) w1 |= m1List[b + 3] << 12;
      m1Head[tf * 2 + 1] = w1;
    }
  }
}
function h2(c, u, sp) {
  const a = prCS[c * 24 + sp], b = prUS[u * 24 + sp];
  return a > b ? a : b;
}

// Phase-2 exact shell (meet-in-the-middle): BFS from solved to depth MITM_DEPTH over
// (cornerPerm, udEdgePerm, slicePerm). A hit gives the exact phase-2 distance and a
// first solving move; a miss proves distance >= MITM_DEPTH + 1.
const MITM_DEPTH = 7;
const MITM_SIZE = 1 << 21;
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
const M8_SIZE = 1 << 23;
const m8Key = new Uint32Array(M8_SIZE).fill(0xFFFFFFFF);
const m8Val = new Uint16Array(M8_SIZE);
function m8Hash(c, u, sp) {
  return (Math.imul(c, 2246822519) ^ Math.imul(u, 3266489917) ^ Math.imul(sp + 1, 668265263)) & (M8_SIZE - 1);
}
function m8Lookup(c, u, sp) {
  const key32 = c * 40320 + u;
  let idx = m8Hash(c, u, sp);
  for (;;) {
    const k = m8Key[idx];
    if (k === 0xFFFFFFFF) return -1;
    if (k === key32 && (m8Val[idx] >> 4) === sp) return m8Val[idx] & 15;
    idx = (idx + 1) & (M8_SIZE - 1);
  }
}
function buildMitm() {
  const qk = new Uint32Array(1200000), qsd = new Uint32Array(1200000);
  let head = 0, tail = 0;
  {
    const idx = mitmHash(0, 0, 0);
    mitmKey[idx] = 0; mitmVal[idx] = 0;
  }
  qk[tail] = 0; qsd[tail] = 0; tail++;
  while (head < tail) {
    const key32 = qk[head], sd = qsd[head];
    head++;
    const d = sd & 15;
    if (d >= MITM_DEPTH) continue;
    const sp = sd >> 4;
    const c = (key32 / 40320) | 0, u = key32 % 40320;
    const cb = c * 10, ub = u * 10, sb = sp * 10;
    for (let pi = 0; pi < 10; pi++) {
      const nc = cornerMove[cb + pi], nu = udMove[ub + pi], nsp = slicePermMove[sb + pi];
      const nkey = nc * 40320 + nu;
      let idx = mitmHash(nc, nu, nsp);
      let exists = false;
      for (;;) {
        const k = mitmKey[idx];
        if (k === 0xFFFFFFFF) break;
        if (k === nkey && (mitmVal[idx] >> 7) === nsp) { exists = true; break; }
        idx = (idx + 1) & (MITM_SIZE - 1);
      }
      if (exists) continue;
      mitmKey[idx] = nkey;
      mitmVal[idx] = nsp * 128 + (d + 1) * 16 + P2INV[pi];
      qk[tail] = nkey; qsd[tail] = nsp * 16 + (d + 1); tail++;
    }
  }
  // Depth-8 shell: states at exact phase-2 distance 8, with a move back to depth 7.
  for (let i = 0; i < tail; i++) {
    const sd = qsd[i];
    if ((sd & 15) !== MITM_DEPTH) continue;
    const sp = sd >> 4;
    const key32 = qk[i];
    const c = (key32 / 40320) | 0, u = key32 % 40320;
    const cb = c * 10, ub = u * 10, sb = sp * 10;
    for (let pi = 0; pi < 10; pi++) {
      const nc = cornerMove[cb + pi], nu = udMove[ub + pi], nsp = slicePermMove[sb + pi];
      if (mitmLookup(nc, nu, nsp) >= 0) continue;
      const nkey = nc * 40320 + nu;
      let idx = m8Hash(nc, nu, nsp);
      for (;;) {
        const k = m8Key[idx];
        if (k === 0xFFFFFFFF) { m8Key[idx] = nkey; m8Val[idx] = nsp * 16 + P2INV[pi]; break; }
        if (k === nkey && (m8Val[idx] >> 4) === nsp) break;
        idx = (idx + 1) & (M8_SIZE - 1);
      }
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
  {
    const pi8 = m8Lookup(c0, u0, sp0);
    if (pi8 >= 0) {
      const rest = mitmPath(cornerMove[c0 * 10 + pi8], udMove[u0 * 10 + pi8], slicePermMove[sp0 * 10 + pi8]);
      return rest === null ? null : [P2[pi8]].concat(rest);
    }
    if (limit < MITM_DEPTH + 2) return null;
  }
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
    {
      const pi8 = m8Lookup(c, u, sp);
      if (pi8 >= 0) {
        if (g + MITM_DEPTH + 1 > bound) return false;
        const rest = mitmPath(cornerMove[c * 10 + pi8], udMove[u * 10 + pi8], slicePermMove[sp * 10 + pi8]);
        if (rest === null) return false;
        found = stack.concat([P2[pi8]], rest);
        return true;
      }
      if (g + MITM_DEPTH + 2 > bound) return false;
    }
    if (g >= bound) return false;
    const rem = bound - g;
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
    return false;
  }
  const start = Math.max(h2(c0, u0, sp0), MITM_DEPTH + 2);
  for (let bound = start; bound <= limit; bound++) {
    if (dfs(0, c0, u0, sp0, -1, bound)) return found;
  }
  return null;
}
const ord1M = new Uint8Array(64 * 18), ord1H = new Uint8Array(64 * 18);
const ord1T = new Uint16Array(64 * 18), ord1F = new Uint16Array(64 * 18), ord1S = new Uint16Array(64 * 18);
const ord1CP = new Uint16Array(64 * 18), ord1SS = new Uint16Array(64 * 18);
function phase1Children(g, t, f, s, prevFace, bound, cpCoord, ssCoord, totalBound, out) {
  const tb = t * 18, fb = f * 18, sb = s * 18;
  const cpb = cpCoord * 18, ssb = ssCoord * 18;
  const base = g * 18;
  const rem1 = bound - g - 1;
  const needCP = g + 1 + maxDistCP > totalBound;
  const needSS = g + 1 + maxDistSS > totalBound;
  const allowed = ALLOWED[prevFace + 1];
  const _minF = minF, _minT = minT, _head = m1Head, _off = m1Off, _list = m1List, _mtf = m1Mtf, _bloom = m1Bloom;
  let cnt = 0;
  for (let ai = 0; ai < allowed.length; ai++) {
    const m = allowed[ai];
    const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
    let hh = _minF[ns * 2187 + nt];
    if (hh > rem1) continue;
    const hf = _minT[ns * 2048 + nf];
    if (hf > hh) { hh = hf; if (hh > rem1) continue; }
    if (hh > rem1 - 2) {
      // Mtf prefilter (cache-resident), then per-tf Bloom, then packed head.
      const tf = nt * 2048 + nf;
      const mtfV = _mtf[tf];
      if (mtfV > hh) { hh = mtfV; if (hh > rem1) continue; }
      const bloom = _bloom[tf];
      const sv = ns + 1;
      if (bloom === 0 || ((bloom >> ((Math.imul(sv, 2654435761) >>> 27) & 31)) & 1) === 0 || ((bloom >> ((Math.imul(sv, 2246822519) >>> 27) & 31)) & 1) === 0) {
        if (8 > rem1) continue;
        hh = 8;
      } else {
      const hb = tf * 2;
      const w0 = _head[hb];
      const bcnt = w0 >>> 24;
      let e = 8;
      if (bcnt !== 0) {
        const e0 = w0 & 4095;
        if ((e0 >> 3) === ns) e = e0 & 7;
        else if ((e0 >> 3) < ns && bcnt > 1) {
          const e1 = (w0 >> 12) & 4095;
          if ((e1 >> 3) === ns) e = e1 & 7;
          else if ((e1 >> 3) < ns && bcnt > 2) {
            const w1 = _head[hb + 1];
            const e2 = w1 & 4095;
            if ((e2 >> 3) === ns) e = e2 & 7;
            else if ((e2 >> 3) < ns && bcnt > 3) {
              const e3 = (w1 >> 12) & 4095;
              if ((e3 >> 3) === ns) e = e3 & 7;
              else if ((e3 >> 3) < ns && bcnt > 4) {
                let ii = _off[tf] + 4;
                const ee = _off[tf + 1];
                for (; ii < ee; ii++) {
                  const v = _list[ii];
                  const vs = v >> 3;
                  if (vs === ns) { e = v & 7; break; }
                  if (vs > ns) break;
                }
              }
            }
          }
        }
      }
      if (e > hh) { hh = e; if (hh > rem1) continue; }
      }
    }
    const ncp = cornerMove18[cpb + m];
    if (needCP && g + 1 + distCP[ncp] > totalBound) continue;
    const nss = ssMove[ssb + m];
    if (needSS && g + 1 + distSS[nss] > totalBound) continue;
    if (out !== null) {
      const o = cnt * 7;
      out[o] = m; out[o + 1] = hh; out[o + 2] = nt; out[o + 3] = nf; out[o + 4] = ns; out[o + 5] = ncp; out[o + 6] = nss;
      cnt++;
    } else {
      const slot = base + cnt++;
      ord1M[slot] = m; ord1H[slot] = hh; ord1T[slot] = nt; ord1F[slot] = nf; ord1S[slot] = ns;
      ord1CP[slot] = ncp; ord1SS[slot] = nss;
    }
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
    const cnt = phase1Children(g, t, f, s, prevFace, bound, cpCoord, ssCoord, 1000000, null);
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
const epBufA = new Uint8Array(12), epBufB = new Uint8Array(12);
// Global bounded seen-table for processed phase-2 states, keyed by (owner, key).
// Resets wholesale when load exceeds 70% (dedupe loss only; replay gate keeps
// every adopted solution valid regardless).
const SEEN_SIZE = 1 << 21;
const seenKey = new Float64Array(SEEN_SIZE).fill(-1);
const seenOwner = new Int32Array(SEEN_SIZE);
let seenCount = 0;
let seenIdCounter = 0;
function seenHash(owner, key) {
  return (Math.imul(owner + 1, 2654435761) ^ Math.imul(key % 4294967296, 40503) ^ Math.imul((key / 4294967296) | 0, 0x9e3779b1)) & (SEEN_SIZE - 1);
}
function seenHas(owner, key) {
  let idx = seenHash(owner, key);
  for (;;) {
    const k = seenKey[idx];
    if (k === -1) return false;
    if (k === key && seenOwner[idx] === owner) return true;
    idx = (idx + 1) & (SEEN_SIZE - 1);
  }
}
function seenAdd(owner, key) {
  if (seenCount > (SEEN_SIZE * 7) / 10) { seenKey.fill(-1); seenCount = 0; }
  let idx = seenHash(owner, key);
  for (;;) {
    const k = seenKey[idx];
    if (k === -1) { seenKey[idx] = key; seenOwner[idx] = owner; seenCount++; return; }
    if (k === key && seenOwner[idx] === owner) return;
    idx = (idx + 1) & (SEEN_SIZE - 1);
  }
}
function improveView(viewCubie, back, origCubie, cubeBest, onImprove, ctx, state, maxLevel) {
  if (state.done) return;
  if (state.seenId === undefined) {
    state.seenId = ++seenIdCounter;
    state.pending = {
      n: 0,
      c8: new Int32Array(2500), u8: new Int32Array(2500), sp: new Int32Array(2500),
      h: new Int32Array(2500), key: new Float64Array(2500),
      moves: new Int32Array(2500 * 40), mlen: new Uint8Array(2500),
      idx: new Int32Array(2500),
    };
    state.pendingKeys = new Set();
    state.prom = 0; state.cand = 0; state.hit = 0; state.improve = 0;
    state.fmProm = new Int32Array(18);
    state.fmOrder = null;
    state.enum = null;
  }
  const t0 = twistOf(viewCubie.co), f0 = flipOf(viewCubie.eo), s0 = sliceOf(viewCubie.ep);
  const cp0 = cornerPermOf(viewCubie.cp), ss0 = s0 * 24 + sliceOrderOf(viewCubie.ep);
  if (state.d1 === undefined) state.d1 = h1(t0, f0, s0);
  function processPending(d1) {
    const P = state.pending;
    if (P.n === 0) return;
    const idx = P.idx;
    for (let i = 0; i < P.n; i++) idx[i] = i;
    const order = Array.prototype.slice.call(idx.subarray(0, P.n));
    order.sort((x, y) => {
      if (P.h[x] !== P.h[y]) return P.h[x] - P.h[y];
      const bx = x * 40, by = y * 40;
      const lx = P.mlen[x], ly = P.mlen[y];
      const lm = lx < ly ? lx : ly;
      for (let i = 0; i < lm; i++) if (P.moves[bx + i] !== P.moves[by + i]) return P.moves[bx + i] - P.moves[by + i];
      return lx - ly;
    });
    let oi = 0;
    try {
      for (; oi < order.length; oi++) {
        const ci = order[oi];
        if (cubeBest.len <= 14) break;
        state.pendingKeys.delete(P.key[ci]);
        if (d1 + P.h[ci] > cubeBest.len + 1) { seenAdd(state.seenId, P.key[ci]); continue; }
        const p2 = phase2Solve(P.c8[ci], P.u8[ci], P.sp[ci], cubeBest.len - d1 + 1, ctx);
        seenAdd(state.seenId, P.key[ci]);
        if (p2 === null) continue;
        state.hit++;
        const mv = [];
        const base = ci * 40;
        for (let i = 0; i < P.mlen[ci]; i++) mv.push(P.moves[base + i]);
        const full = simplify(back(simplify(mv.concat(p2))));
        if (full.length < cubeBest.len && replayOk(origCubie, full)) {
          cubeBest.len = full.length;
          cubeBest.moves = full;
          state.improve++;
          onImprove();
        }
      }
    } catch (e) {
      // Compact unprocessed candidates to the front, preserving their records.
      let w = 0;
      for (let r = oi; r < order.length; r++) {
        const ci = order[r];
        if (w !== ci) {
          P.c8[w] = P.c8[ci]; P.u8[w] = P.u8[ci]; P.sp[w] = P.sp[ci];
          P.h[w] = P.h[ci]; P.key[w] = P.key[ci]; P.mlen[w] = P.mlen[ci];
          P.moves.copyWithin(w * 40, ci * 40, ci * 40 + 40);
        }
        w++;
      }
      P.n = w;
      throw e;
    }
    P.n = 0;
    state.pendingKeys.clear();
  }
  function collectCandidate(d1) {
    const en = state.enum;
    const c8 = en.frCP[en.depth];
    const sp = en.frSS[en.depth] % 24;
    let cur = epBufA, nxt = epBufB;
    cur.set(viewCubie.ep);
    const stack = en.stack;
    for (let i = 0; i < stack.length; i++) {
      const mb = stack[i] * 12;
      for (let to = 0; to < 12; to++) nxt[to] = cur[MEP[mb + to]];
      const tmp = cur; cur = nxt; nxt = tmp;
    }
    const u8 = rankPerm(cur, 8);
    const key = (c8 * 40320 + u8) * 24 + sp;
    if (seenHas(state.seenId, key) || state.pendingKeys.has(key)) return;
    const hh = h2(c8, u8, sp);
    state.cand++;
    if (d1 + hh <= 18) { state.prom++; if (stack.length > 0) state.fmProm[stack[0]]++; }
    if (d1 + hh > cubeBest.len + 1) { seenAdd(state.seenId, key); return; }
    state.pendingKeys.add(key);
    const P = state.pending;
    const i = P.n++;
    P.c8[i] = c8; P.u8[i] = u8; P.sp[i] = sp; P.h[i] = hh; P.key[i] = key;
    P.mlen[i] = stack.length;
    const base = i * 40;
    for (let j = 0; j < stack.length; j++) P.moves[base + j] = stack[j];
    if (P.n >= 2500) processPending(d1);
  }
  function enumerateLevel(d1, fm) {
    let en = state.enum;
    if (en === null || en.d1 !== d1 || en.fm !== fm) {
      en = {
        d1, fm, depth: 0, stack: [],
        frT: new Int32Array(64), frF: new Int32Array(64), frS: new Int32Array(64),
        frPF: new Int32Array(64), frCP: new Int32Array(64), frSS: new Int32Array(64),
        frNext: new Int32Array(64), frCnt: new Int32Array(64),
        frKids: [],
      };
      for (let i = 0; i < 64; i++) en.frKids.push(new Int32Array(18 * 7));
      en.frT[0] = t0; en.frF[0] = f0; en.frS[0] = s0; en.frPF[0] = -1; en.frCP[0] = cp0; en.frSS[0] = ss0;
      en.frNext[0] = 0; en.frCnt[0] = -1;
      state.enum = en;
    }
    while (en.depth >= 0) {
      const depth = en.depth;
      if (en.frCnt[depth] < 0) {
        if (++ctx.n > ctx.cap) throw BUDGET;
        const t = en.frT[depth], f = en.frF[depth], s = en.frS[depth];
        if (t === 0 && f === 0 && s === GS) {
          if (depth === d1) collectCandidate(d1);
          en.frCnt[depth] = 0;
        } else if (depth >= d1 || cubeBest.len <= 14) {
          en.frCnt[depth] = 0;
        } else {
          en.frCnt[depth] = phase1Children(depth, t, f, s, en.frPF[depth], d1, en.frCP[depth], en.frSS[depth], cubeBest.len, en.frKids[depth]);
          en.frNext[depth] = 0;
          if (depth === 0 && fm >= 0) {
            const kids = en.frKids[0];
            let lo = -1;
            for (let i = 0; i < en.frCnt[0]; i++) if (kids[i * 7] === fm) { lo = i; break; }
            if (lo < 0) { en.frCnt[0] = 0; } else { en.frNext[0] = lo; en.frCnt[0] = lo + 1; }
          }
        }
      }
      if (en.frNext[depth] < en.frCnt[depth]) {
        const o = en.frNext[depth] * 7;
        en.frNext[depth]++;
        const kids = en.frKids[depth];
        const m = kids[o];
        en.stack.push(m);
        en.depth = depth + 1;
        const nd = en.depth;
        en.frT[nd] = kids[o + 2]; en.frF[nd] = kids[o + 3]; en.frS[nd] = kids[o + 4];
        en.frPF[nd] = FACE[m]; en.frCP[nd] = kids[o + 5]; en.frSS[nd] = kids[o + 6];
        en.frNext[nd] = 0; en.frCnt[nd] = -1;
      } else {
        if (depth > 0) en.stack.pop();
        en.depth = depth - 1;
      }
    }
    state.enum = null;
  }
  if (state.fm === undefined) state.fm = 0;
  while (state.d1 <= maxLevel && state.d1 < cubeBest.len && cubeBest.len > 14) {
    const d1 = state.d1;
    if (state.fm === 0) {
      if (d1 >= 13) {
        state.fmOrder = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
          .sort((x, y) => (state.fmProm[y] - state.fmProm[x]) || (x - y));
      } else {
        state.fmOrder = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
      }
    }
    while (state.fm < 18) {
      enumerateLevel(d1, state.fmOrder[state.fm]);
      processPending(d1);
      state.fm++;
      if (cubeBest.len <= 14) break;
    }
    if (state.fm >= 18) { state.fm = 0; state.d1 = d1 + 1; }
    if (cubeBest.len <= 14) break;
  }
  if (cubeBest.len <= 14 || state.d1 >= cubeBest.len) state.done = true;
}

const STAGE_CAP = 2000000;
const IMPROVE_BUDGET = 22000000;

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
  // Deep pass in rounds over all (cube, view) pairs. Enumeration resumes mid-level
  // across slices (state.enum persists), so slices make true progress. Rounds A/B
  // complete shallow levels everywhere; later rounds sample deeper levels in
  // priority order (longest current best first, then most promising candidates).
  for (const cube of cubes) {
    if (cube.cubie === null) { cube.lb = 0; continue; }
    const s0 = sliceOf(cube.cubie.ep);
    const lbCP = distCP[cornerPermOf(cube.cubie.cp)];
    const lbSS = distSS[s0 * 24 + sliceOrderOf(cube.cubie.ep)];
    cube.lb = lbCP > lbSS ? lbCP : lbSS;
  }
  function pairScore(pair) {
    const st = pair.cube.states[pair.v];
    return (st.prom || 0) + (st.hit || 0) * 30 + (st.improve || 0) * 200;
  }
  function cubeGap(cube) { return cube.best.len - cube.lb; }
  const active = cubes.filter((c) => c.cubie !== null && c.best.moves !== null && c.best.len > 14);
  const order = active.slice().sort((a, b) => (cubeGap(b) - cubeGap(a)) || (b.best.len - a.best.len) || (a.id < b.id ? -1 : 1));
  const pairs = [];
  for (const cube of order) {
    for (let v = 0; v < 6; v++) {
      if (cube.views[v] && cube.views[v].cubie !== null) pairs.push({ cube, v });
    }
  }
  let budgetLeft = IMPROVE_BUDGET;
  function runPair(pair, maxLevel, cap) {
    if (budgetLeft <= 0 || cap <= 0) return;
    const cube = pair.cube, v = pair.v;
    if (cube.best.len <= 14 || cube.states[v].done) return;
    const ctx = { n: 0, cap: Math.min(cap, budgetLeft) };
    try {
      improveView(cube.views[v].cubie, cube.views[v].back, cube.cubie, cube.best, () => writeCube(cube), ctx, cube.states[v], maxLevel);
    } catch (e) { if (e !== BUDGET) { /* keep best so far */ } }
    budgetLeft -= ctx.n;
  }
  for (const pair of pairs) runPair(pair, 11, 120000);
  // Round B: level 12 for the most promising views per cube (hit-rate feedback
  // via pairScore); cubes with a larger best-minus-lower-bound gap get more views.
  for (const cube of order) {
    const cpairs = pairs.filter((pr) => pr.cube === cube).sort((x, y) =>
      (pairScore(y) - pairScore(x)) || (x.v - y.v));
    const nViews = cubeGap(cube) >= 10 ? 3 : 2;
    for (let i = 0; i < cpairs.length && i < nViews; i++) runPair(cpairs[i], 12, 520000);
  }
  for (let pass = 0; pass < 14 && budgetLeft > 0; pass++) {
    const maxLevel = 13 + Math.max(0, (pass - 2) >> 1);
    const ranked = pairs.slice().sort((x, y) =>
      (cubeGap(y.cube) - cubeGap(x.cube)) ||
      (y.cube.best.len - x.cube.best.len) ||
      (pairScore(y) - pairScore(x)) ||
      (x.cube.id < y.cube.id ? -1 : x.cube.id > y.cube.id ? 1 : 0) ||
      (x.v - y.v));
    let anyOpen = false;
    const served = new Map();
    for (const pair of ranked) {
      if (budgetLeft <= 0) break;
      if (pair.cube.best.len <= 14 || pair.cube.states[pair.v].done) continue;
      anyOpen = true;
      const limitViews = pair.cube.best.len >= 19 ? 3 : pair.cube.best.len >= 18 ? 2 : 1;
      const nServed = served.get(pair.cube) || 0;
      if (nServed >= limitViews) continue;
      served.set(pair.cube, nServed + 1);
      const gap = cubeGap(pair.cube);
      const slice = 600000 + gap * 60000;
      runPair(pair, maxLevel, slice > 1200000 ? 1200000 : slice);
    }
    if (!anyOpen) break;
  }
  for (const cube of cubes) writeCube(cube);
}
main();
