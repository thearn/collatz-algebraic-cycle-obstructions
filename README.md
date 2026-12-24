# collatz-algebraic-cycle-obstructions

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000113.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000113)

A Lean 4 formalization of 15 algebraic, companion-matrix, and cyclotomic obstructions to integer cycles of classical `3x + 1` and generalized `(p, q)`-Collatz maps, proved without Baker's theory of linear forms in logarithms or finite computational cutoffs.

Throughout, for coprime integers `p ≥ 2` and `q ≥ 1`, an odd-step cycle of length `o ≥ 1` and total `p`-adic valuation `k ≥ 1` with exponent word `a : Fin o → ℕ` (`∑ a_i = k`) satisfies the cycle equation `(p^k - q^o) x_0 = B_0(a)`, where `B_0(a) = ∑_{r=0}^{o-1} q^{o - 1 - r} p^{A_r}` and `A_r = ∑_{j < r} a_j`.

**Contents**

- [Why these obstructions matter](#why-these-obstructions-matter)
- [Results at a glance](#results-at-a-glance)
- [1. Stern–Brocot rigidity and Christoffel cycles](#1-sternbrocot-rigidity-and-christoffel-cycles)
- [2. Companion-matrix defect determinants and swap exclusions](#2-companion-matrix-defect-determinants-and-swap-exclusions)
- [3. Cyclotomic prime-power m-circuits and equal-valley 2-circuits](#3-cyclotomic-prime-power-m-circuits-and-equal-valley-2-circuits)
- [Building and verification](#building-and-verification)
- [Background, scope, and what is new](#background-scope-and-what-is-new)

## Why these obstructions matter

A central obstacle to ruling out nontrivial integer cycles of the `3x + 1` map (and its `(p, q)` generalizations `x ↦ (qx + 1)/p^{a_i}`) is that the cycle denominator `p^k - q^o` can be small relative to `p^k` when `k / o` is a close rational approximation to `log_p q`. Standard non-existence results for `m`-circuits (beginning with Steiner 1978 for `1`-circuits and extended by Simons and de Weger 2005 to `m ≤ 68` and Hercher 2023 to `m ≤ 91`; see Lagarias 1985 and Eliahou 1993 for background) combine the cycle equation with lower bounds on linear forms in logarithms (Baker's theorem / Rhin's bounds) and computational verification.

This formalization examines what can be proved purely algebraically from the divisibility `(p^k - q^o) ∣ B_0(a)` without linear forms in logarithms:

1. For **Christoffel (balanced) words** `a_j = ⌊(j+1)k/o⌋ - ⌊jk/o⌋` (which minimize the cyclic maximum of the cycle numerator and appear as extremal structures in Collatz cycle functionals; see Halbeisen and Hungerbühler 1997 and Fernández and Ibáñez 2026), the Stern–Brocot mediant recurrence forces `gcd(p^k - q^o, B_0) ∣ (p - 1)`. For `3x + 1` this reproves, by a different route, the positive-integer content of Knight's theorem (2026): no nontrivial positive integer cycle has a Christoffel word (the fixed point `1`, at `(o, k) = (1, 2)`, is the only positive one). The general statement excludes nontrivial positive integer Christoffel cycles for all odd `q ≥ 3` (including the minimal-`k` convergent regime where `2^k - q^o` is smallest) and classifies all signed primitive integer Christoffel `3x + 1` cycles.
2. For **perturbations of Christoffel words** by a prefix-sum defect vector `δ : Fin o → ℕ`, the companion matrix `C(o, p)` of `X^o - p` turns the divisibility condition into a determinant divisibility in `ℤ`, which can be bounded by diagonal equilibration plus Hadamard's inequality and shown nonzero modulo `2` for `p = 2`. This yields explicit upper bounds on `(2^k - 3^o)^2` at minimal `k` and unconditional exclusions in the non-minimal-`k` regime `2 q^o ≤ 2^k`.
3. For **general prime-power `m = p^a`-circuits** and **equal-valley 2-circuits**, working modulo the `p^a`-th cyclotomic polynomial `Φ_{p^a}` (via its companion matrix of dimension `d = (p - 1) p^{a-1}`) excludes prime-power `m`-circuits on an explicit 2D cumulative-spread polytope even in the minimal-`k` regime without Baker's theorem, while factoring the 2-circuit numerator directly yields even-`k` and non-minimal-`k` exclusions and exponential lower bounds on cycle minima.

None of these theorems resolves the Collatz conjecture or excludes arbitrary parity words; each applies to a clearly delineated structural family and parameter regime, stated explicitly below.

## Results at a glance

| Family | Main statements | Compared theorems |
|---|---|---|
| Stern–Brocot & Christoffel cycles | Mediant recurrence and `2 × 2` determinant identity; `gcd(p^k - q^o, B_0) ∣ (p - 1)`; no nontrivial positive Christoffel `(2, q)`-cycles; complete signed primitive `3x + 1` classification | `collatz_christoffel_stern_brocot_determinant`, `collatz_christoffel_universal_gcd_rigidity`, `collatz_no_nontrivial_integer_christoffel_cycle`, `collatz_complete_signed_christoffel_3x1_classification` |
| Companion-matrix defect bounds | Universal defect-determinant divisibility; diagonal-equilibrated Hadamard bound; mod-2 nonvanishing; two-block, negative-defect, and `B`-block swap bounds & non-minimal-`k` exclusions | `collatz_companion_defect_det_dvd`, `collatz_companion_circulant_equilibrated_hadamard`, `collatz_mod2_defect_det_nonvanishing`, `collatz_two_block_linear_swap_exclusion`, `collatz_negative_defect_linear_swap_exclusion`, `collatz_universal_b_block_linear_swap_exclusion` |
| Cyclotomic `m`-circuits & 2-circuits | Prime-power `m = p^a`-circuit exclusion on a 2D spread polytope; equal-valley 2-circuit exact gcd divisibility, even-`k` exclusion, non-minimal-`k` exclusion, and `x_0` lower bound | `collatz_no_prime_pow_pq_general_m_circuit`, `collatz_equal_valley_two_circuit_divisibility`, `collatz_general_pq_no_even_k_equal_valley_two_circuit`, `collatz_no_nonminimal_k_equal_valley_two_circuit`, `collatz_equal_valley_two_circuit_exp_xmin_lower_bound` |

Every theorem named below is a compared declaration in [`comparator.json`](comparator.json).

## 1. Stern–Brocot rigidity and Christoffel cycles

For `p, q, o, k : ℕ`, define the balanced word `balancedWord o k j = ⌊(j + 1)k / o⌋ - ⌊jk / o⌋` and the Christoffel numerator
`christoffelB0 p q o k = ∑_{r=0}^{o-1} q^{o - 1 - r} p^{⌊rk / o⌋}`.

- **Mediant recurrence and determinant identity** (`collatz_christoffel_stern_brocot_determinant`). For `p ≥ 1` and any Farey-adjacent pairs `(o_1, k_1), (o_2, k_2)` with `o_1, o_2 ≥ 1` and `k_2 o_1 = k_1 o_2 + 1`:
  1. `B_0(o_1 + o_2, k_1 + k_2) = q^{o_2} B_0(o_1, k_1) + p^{k_1} B_0(o_2, k_2)`;
  2. `B_0(o_1, k_1)(p^{k_2} - q^{o_2}) - B_0(o_2, k_2)(p^{k_1} - q^{o_1}) = (p - 1) p^a q^b` for some `a, b : ℕ`.
- **Universal coprimality** (`collatz_christoffel_universal_gcd_rigidity`). For coprime `p ≥ 2, q ≥ 1` and coprime `o ≥ 1, k ≥ 1` with `q^o < p^k`, `gcd(p^k - q^o, B_0(p, q, o, k)) ∣ (p - 1)`. In particular, when `p = 2` and `q` is odd, `gcd(2^k - q^o, B_0(2, q, o, k)) = 1`.
- **No nontrivial positive Christoffel `(2, q)`-cycles** (`collatz_no_nontrivial_integer_christoffel_cycle`).
  1. For every odd `q ≥ 3` and every coprime pair `(o, k)` with `o ≥ 2, k ≥ 1`, there is no `x : Fin o → ℕ` with `x_i ≥ 1` solving `2^{a_i} x_{(i+1) mod o} = q x_i + 1` for `a_i = balancedWord o k i`.
  2. For classical `3x + 1` and arbitrary `o ≥ 1, k ≥ 1` (without assuming `gcd(o, k) = 1`), every positive integer Christoffel cycle has `k = 2o` and `x_i = 1` for all `i`.
- **Signed primitive Christoffel `3x + 1` classification** (`collatz_complete_signed_christoffel_3x1_classification`). For coprime `o ≥ 1, k ≥ 1`, `|2^k - 3^o| ∣ B_0(2, 3, o, k)` if and only if `(o, k) ∈ {(1, 2), (1, 1), (2, 3)}`, corresponding to the integer cycles `1`, `-1`, and `-5 → -7`.

*Proof idea.* The mediant recurrence follows by splitting `Finset.range (o_1 + o_2)` into `o_1` and `o_2` and using `k_2 o_1 - k_1 o_2 = 1` to identify `⌊r(k_1 + k_2)/(o_1 + o_2)⌋`. Induction along the Stern–Brocot tree preserves the `2 × 2` determinant up to powers of `p` and `q`; since `gcd(p^k - q^o, p q) = 1`, any common divisor of `p^k - q^o` and `B_0` must divide `p - 1`. For positive cycles, a direct `ℕ`-induction yields `(2^k - q^o) x_0 = B_0(2, q, o, k)`, forcing `2^k - q^o = 1`, which is excluded for `o ≥ 2` and odd `q ≥ 3` by elementary modular arithmetic (and for `q = 3` without coprimality by reducing to `g = gcd(o, k)`).

## 2. Companion-matrix defect determinants and swap exclusions

Let `C(o, p) = companionRad o p ∈ M_o(ℤ)` be the companion matrix of `X^o - p`.

- **Defect-determinant divisibility** (`collatz_companion_defect_det_dvd`). For coprime `p ≥ 2, q ≥ 1`, coprime `o ≥ 1, k ≥ 1` with `q^o < p^k`, and any prefix-sum defect `δ : Fin o → ℕ`, the gcd of `p^k - q^o` and the perturbed numerator `∑_r q^{o-1-r} p^{⌊rk/o⌋ + δ_r}` divides
  `det((p - 1)I + (C(o, p) - I) ∑_r (p^{δ_r} - 1) C(o, p)^{o - 1 - (rk) mod o})`.
- **Diagonal-equilibrated Hadamard bound** (`collatz_companion_circulant_equilibrated_hadamard`). For `o ≥ 1, p ≥ 1` and any `c : Fin o → ℤ`,
  `|det(∑_j c_j C(o, p)^j)|^2 ≤ (∑_j c_j^2 p^{2j/o})^o`.
- **Mod-2 nonvanishing** (`collatz_mod2_defect_det_nonvanishing`). For `o ≥ 1` and `c : Fin o → ℤ` with `c_0` odd, `det(∑_j c_j C(o, 2)^j) ≠ 0`.
- **Two-block positive-defect bounds** (`collatz_two_block_linear_swap_exclusion`). For `3x + 1` with `o ≥ 4`, coprime `o, k` (`3^o < 2^k`), and two disjoint non-adjacent rotation-rank intervals `[a_1, b_1]` and `[a_2, b_2]` (`1 ≤ a_1 ≤ b_1`, `b_1 + 2 ≤ a_2 ≤ b_2`, `b_2 + 1 < o`), the telescoped defect determinant is nonzero; divisibility by `2^k - 3^o` implies `(2^k - 3^o)^2 ≤ (1 + 4 · 2^{2(b_2 + 1)/o})^o`; and in the non-minimal-`k` regime `2 · 3^o ≤ 2^k` with `b_2 + 1 ≤ 2o - k`, `2^k - 3^o` does not divide the numerator.
- **Single-block negative-defect bounds** (`collatz_negative_defect_linear_swap_exclusion`). For `3x + 1` with `o ≥ 2`, coprime `o, k` (`3^o < 2^k`), and a rotation-rank interval `[c, d]` (`1 ≤ c ≤ d`, `d + 1 < o`; note `d + 1 < o` and `k > o` imply `⌊rk/o⌋ ≥ 1` whenever the indicator is `1`, so `ℕ` subtraction does not truncate), the complementary defect determinant is nonzero; divisibility implies `(2^k - 3^o)^2 ≤ (1 + 2 · 2^{2(o - c)/o})^o`; and when `2 · 3^o ≤ 2^k` and `k - o ≤ c`, `2^k - 3^o` does not divide the numerator.
- **General `B`-block `(2, q)`-exclusion** (`collatz_universal_b_block_linear_swap_exclusion`). For odd `q ≥ 3`, coprime `o ≥ 2, k ≥ 1` with `2 q^o ≤ 2^k`, `b_max + 1 < o`, `B ≥ 1`, and `(2B)^o · 2^{2(b_max + 1)} < (q^2 - 1)^o`, no binary defect set `S : Fin o → Bool` whose defect matrix equals `∑_j c_j C(o, 2)^j` with `c_0 = 1`, `|c_j| ≤ 1`, `c_j = 0` for `j > b_max + 1`, and at most `2B` nonzero terms for `j ≥ 1` yields a numerator divisible by `2^k - q^o`.

*Proof idea.* Working modulo `M = gcd(p^k - q^o, B_0(δ))`, both `p` and `q` are units in `ℤ/Mℤ` satisfying `p^k = q^o`. Using Bézout integers `u o + v k = 1` from `gcd(o, k) = 1`, the unit `t = p^u q^v ∈ (ℤ/Mℤ)ˣ` satisfies `t^o = p` and `t^k = q`. The Vandermonde vector `(1, t, ..., t^{o-1})` is an eigenvector of `C(o, p)` modulo `M`, and `M ∣ B_0(δ)` implies the defect matrix kills this vector modulo `M`, so `M` divides its determinant via the adjugate identity. Conjugating `∑ c_j C(o, p)^j` by `diag(1, p^{1/o}, ..., p^{(o-1)/o})` produces a real circulant matrix with constant squared row norm `∑ c_j^2 p^{2j/o}`, giving the Hadamard bound (`TauCeti.Analysis.InnerProductSpace.Gram.Hadamard`). Modulo `2`, `C(o, 2)` is strictly upper-triangular, so `c_0` odd makes the determinant odd. In the minimal-`k` regime `q^o < 2^k < 2 q^o`, the theorems yield explicit upper bounds on `(2^k - 3^o)^2` rather than unconditional non-existence.

## 3. Cyclotomic prime-power m-circuits and equal-valley 2-circuits

- **Prime-power `m`-circuits on a 2D spread polytope** (`collatz_no_prime_pow_pq_general_m_circuit`). Let `2 ≤ p_0 < q_0` be coprime, `p` prime, `a ≥ 1`, `m = p^a`, `d = (p - 1) p^{a-1}`, and `r', s' ≥ 1` with `q_0^{r'} < p_0^{r' + s'}`. Consider any `m`-circuit with valley lengths `rv : Fin m → ℕ` (`∑ rv = m r'`) and jump excesses `sv : Fin m → ℕ` (`∑ sv = m s'`, `sv_i ≥ 1`) such that:
  1. `rv_j + sv_{(j-1) mod m}` is not `p^{a-1}`-periodic;
  2. the cumulative deviations `∑_{u < i} (rv_u - r')` and `∑_{u < i} (sv_u - s')` have spreads at most `E_r` and `E_s` satisfying `(4d)^d q_0^{2d E_r} p_0^{2d E_s} ≤ p_0^{2d r'}`.
  Then `p_0^{m(r' + s')} - q_0^{m r'}` does not divide the scaled circuit numerator `∑_j (q_0^{rv_j} - p_0^{rv_j}) q_0^{m r' - ∑_{u ≤ j} rv_u} p_0^{∑_{u < j} (rv_u + sv_u)}`. (The hypotheses `p_0 < q_0` and `∑ rv = m r'` ensure neither `ℕ` subtraction truncates.)
- **Equal-valley 2-circuit exact divisibility** (`collatz_equal_valley_two_circuit_divisibility`). For coprime `p ≥ 2, q ≥ 1`, `r ≥ 1`, `1 ≤ s_0 ≤ s_1`, and `q^{2r} < p^{2r + s_0 + s_1}`, any `M : ℕ` dividing both `p^{2r + s_0 + s_1} - q^{2r}` and `(q^r - p^r)(q^r + p^{r + s_0})` divides `(p^{s_1 - s_0} - 1)(p^{s_0 + s_1} - 1)`. For `3x + 1` with `s_0 < s_1`, divisibility implies `2^{2r + s_0 + s_1} - 3^{2r} ≤ (2^{s_1 - s_0} - 1)(2^{s_0 + s_1} - 1)`.
- **Even-`k` equal-valley 2-circuits** (`collatz_general_pq_no_even_k_equal_valley_two_circuit`). For coprime `2 ≤ p < q < p^2`, `r, m ≥ 1` with `q^{2r} < p^{2m}`, and distinct `s_0, s_1 ≥ 1` with `2r + s_0 + s_1 = 2m`, `p^{2m} - q^{2r}` does not divide `((q^r - p^r)/(q - p))(q^r + p^{r + s_0})` (the division by `q - p` is exact).
- **Non-minimal-`k` equal-valley 2-circuits for `3x + 1`** (`collatz_no_nonminimal_k_equal_valley_two_circuit`). For `r ≥ 1`, `2 · 3^{2r} ≤ 2^k` (even or odd `k`), and distinct `s_0, s_1 ≥ 1` with `2r + s_0 + s_1 = k`, `2^k - 3^{2r}` does not divide `(3^r - 2^r)(3^r + 2^{r + s_0})`. Together with the even-`k` exclusion, the only equal-valley 2-circuit case for `3x + 1` that these arguments leave open is the single minimal odd integer `k = ⌊2r log_2 3⌋ + 1`. Simons (2005) excludes every nontrivial `3x + 1` 2-cycle, this case included, using linear forms in logarithms and computation; the statements here give the cases above without that input.
- **Exponential lower bound on `x_0`** (`collatz_equal_valley_two_circuit_exp_xmin_lower_bound`). For `r ≥ 1`, `1 ≤ s_0 < s_1`, `2r + s_0 + s_1 = k`, `3^{2r} < 2^k`, and `(2^k - 3^{2r}) x_0 = (3^r - 2^r)(3^r + 2^{r + s_0})`, we have `16^r < 3 · 9^r · x_0` (i.e., `x_0 > (1/3)(16/9)^r`), and if `s_1 = s_0 + 1` then `4^r < 6 x_0` (i.e., `x_0 > (1/6) 4^r`).

*Proof idea (prime-power `m`-circuits).* The homogenized cyclotomic factor `Ψ = Φ_{p^a}(p_0^{r' + s'}, q_0^{r'})` divides `p_0^{m(r' + s')} - q_0^{m r'}` and satisfies `Ψ > p_0^{d(r' + s')}`. Reducing the circuit numerator modulo `Ψ` replaces `q_0^{r'}` by `t · p_0^{r' + s'}` where `t` is a root of `Φ_{p^a}` modulo `Ψ`, producing a polynomial in the `d × d` companion matrix of `Φ_{p^a}`. Non-`p^{a-1}`-periodicity of `rv_j + sv_{j-1}` forces this polynomial to be nonzero and hence (by irreducibility of `Φ_{p^a}` over `ℚ`) its companion determinant is a nonzero integer divisible by `Ψ`, while Hadamard's inequality bounds the squared determinant by `(4d)^d q_0^{2d E_r} p_0^{2d E_s} p_0^{2d s'} ≤ p_0^{2d(r' + s')}`, contradicting `Ψ > p_0^{d(r' + s')}`.

## Building and verification

`lake build` builds `Challenge`, `Solution`, and the package root on Lean `v4.38.0-rc2` (with Mathlib and Tau Ceti in `Solution.lean`; `Challenge.lean` imports only Lean core and Mathlib). All 15 compared theorems depend only on `propext`, `Quot.sound`, and `Classical.choice`.

```bash
lake build
lake comparator --config comparator.json --json
```

## Background, scope, and what is new

**Prior background.** Steiner (1978) introduced the circuit decomposition and ruled out nontrivial `1`-circuits of `3x + 1` using linear forms in logarithms. Lagarias (1985) surveys the cycle equation and `(p, q)` generalizations, and Eliahou (1993) derived lower bounds on nontrivial cycle lengths. Simons (2005) ruled out all nontrivial `3x + 1` 2-cycles, Simons and de Weger (2005) all `m`-cycles for `m ≤ 68`, and Hercher (2023) all `m`-cycles for `m ≤ 91`, each relying on Baker/Rhin bounds and computation; Simons (2008) carried the method to generalized Syracuse problems, including the `px + 1` and `px + q` maps, for bounded `m`. Barina (2025) verified convergence of `3x + 1` for all starting values below `2^71`. Halbeisen and Hungerbühler (1997) showed that balanced parity words are extremal for the minimum element of a rational cycle, and Fernández and Ibáñez (2026) study Christoffel words as extremal structures in Collatz dynamics. Knight (2026) parametrized the high rational cycles of given length and odd density by upper Christoffel words and proved that none of them is integral. Section 1 adapts this: `collatz_no_nontrivial_integer_christoffel_cycle` reproves the exclusion of nontrivial positive integer Christoffel `3x + 1` cycles through the Stern–Brocot determinant identity and extends it to `(2, q)` maps for every odd `q ≥ 3`; the signed classification, which retains the integral cycles `-1` and `-5 → -7`, is a separate statement.

**Scope and limitations.** The results here are strictly complementary to Baker-type methods:
- They avoid linear forms in logarithms and finite computational searches, and apply uniformly across families of `(p, q)` maps and arbitrarily large prime powers `m = p^a`. For `3x + 1` the prime-power circuit statement adds cases only for `m > 91` (Hercher 2023), the equal-valley 2-circuit statements are subsumed by Simons (2005), and in the non-minimal-`k` regime `2 · 3^o ≤ 2^k` the minimum-element bound together with Barina's verification already excludes cycles of length up to about `5 · 10^21`, so the gain there is uniformity without computation rather than new cases. In particular, both the Christoffel-cycle exclusions (Section 1) and the prime-power `m`-circuit exclusion on the 2D spread polytope (Section 3) hold unconditionally even in the minimal-`k` regime where `p^k - q^o` can be small relative to `p^k`.
- In exchange, each theorem imposes an explicit structural or parameter restriction: Christoffel balance (Section 1), bounded-block companion defects and `2 q^o ≤ 2^k` for unconditional exclusion (Section 2, while minimal `k` gives an upper bound on `(2^k - 3^o)^2`), the 2D cumulative-spread polytope and non-`p^{a-1}`-periodicity for prime-power `m`-circuits (Section 3), or equal valley lengths for 2-circuits (Section 3, where the minimal odd `k` case remains open without a lower bound on `|2^k - 3^{2r}|`).

**Novelty.** The proofs and formalizations were developed in this repository. The positive classical Christoffel exclusion is a new proof of a case of Knight's theorem; the `(p, q)` gcd rigidity, the `(2, q)` extension, the signed classification, and the results of Sections 2 and 3 are not known to have appeared before. Because a comprehensive search of the Collatz literature has not been carried out for every intermediate divisibility, companion-matrix bound, or special-case exclusion, no priority is claimed where prior appearance is unknown.
