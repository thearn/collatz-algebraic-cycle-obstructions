module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

namespace CollatzAlgebraicCycleObstructions

/-- Cyclic shift permutation `i ↦ (i + 1) mod o` on `Fin o`. -/
def cycPerm (o : ℕ) : Equiv.Perm (Fin o) := finRotate o

/-- Balanced (Christoffel) integer word of length `o` and sum `k`:
`a_j = ⌊(j + 1) k / o⌋ - ⌊j k / o⌋`. -/
def balancedWord (o : ℕ) (k : ℤ) (j : Fin o) : ℤ :=
  ((j.val + 1 : ℤ) * k) / (o : ℤ) - ((j.val : ℤ) * k) / (o : ℤ)

/-- Integer Christoffel `(p, q)`-Collatz cycle numerator
`B₀(p, q, o, k) = ∑ r ∈ Finset.range o, q^(o - 1 - r) * p^(⌊r k / o⌋)`. -/
def christoffelB0 (p q o k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range o, q ^ (o - 1 - r) * p ^ ((r * k) / o)

/-- Companion matrix `C(o, p) ∈ M_o(ℤ)` of `X^o - p`. -/
def companionRad (o : ℕ) (p : ℤ) : Matrix (Fin o) (Fin o) ℤ :=
  fun i j => if i.val + 1 = j.val then 1 else if i.val + 1 = o ∧ j.val = 0 then p else 0

/-! ### 1. Stern–Brocot Rigidity and Christoffel Cycle Classification -/

/-- Mediant recurrence and `2 × 2` determinant identity for `christoffelB0` on any
Farey-adjacent pair `(o₁, k₁), (o₂, k₂)` with `k₂ * o₁ = k₁ * o₂ + 1` (`1 ≤ p`, `1 ≤ o₁, o₂`). -/
theorem collatz_christoffel_stern_brocot_determinant
    (p q o₁ k₁ o₂ k₂ : ℕ) (hp : 1 ≤ p) (ho₁ : 1 ≤ o₁) (ho₂ : 1 ≤ o₂)
    (hfarey : k₂ * o₁ = k₁ * o₂ + 1) :
    christoffelB0 p q (o₁ + o₂) (k₁ + k₂) =
      q ^ o₂ * christoffelB0 p q o₁ k₁ + p ^ k₁ * christoffelB0 p q o₂ k₂ ∧
    ∃ a b : ℕ,
      (christoffelB0 p q o₁ k₁ : ℤ) * ((p : ℤ) ^ k₂ - (q : ℤ) ^ o₂) -
      (christoffelB0 p q o₂ k₂ : ℤ) * ((p : ℤ) ^ k₁ - (q : ℤ) ^ o₁) =
        ((p : ℤ) - 1) * (p : ℤ) ^ a * (q : ℤ) ^ b := by
  sorry

/-- For coprime `p ≥ 2, q ≥ 1` and coprime `o ≥ 1, k ≥ 1` with `q^o < p^k`,
`Nat.gcd (p^k - q^o) (christoffelB0 p q o k) ∣ (p - 1)`. -/
theorem collatz_christoffel_universal_gcd_rigidity
    (p q o k : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (hcop_pq : Nat.Coprime p q)
    (ho : 1 ≤ o) (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k) (hpk : q ^ o < p ^ k) :
    Nat.gcd (p ^ k - q ^ o) (christoffelB0 p q o k) ∣ (p - 1) := by
  sorry

/-- (1) For every odd `q ≥ 3` and coprime `o ≥ 2, k ≥ 1`, there is no positive integer cycle
`x : Fin o → ℕ` solving `2^(balancedWord o k i).toNat * x (cycPerm o i) = q * x i + 1`.
(2) For `q = 3` and arbitrary `o ≥ 1, k ≥ 1` (without coprimality), every such positive
integer cycle has `k = 2 * o` and `x i = 1` for all `i`. -/
theorem collatz_no_nontrivial_integer_christoffel_cycle :
    (∀ (q o k : ℕ), 3 ≤ q → q % 2 = 1 → 2 ≤ o → 1 ≤ k → Nat.Coprime o k →
      ¬ ∃ x : Fin o → ℕ, (∀ i : Fin o, 1 ≤ x i) ∧
        ∀ i : Fin o, 2 ^ (balancedWord o (k : ℤ) i).toNat * x (cycPerm o i) = q * x i + 1) ∧
    (∀ (o k : ℕ), 1 ≤ o → 1 ≤ k →
      ∀ x : Fin o → ℕ, (∀ i : Fin o, 1 ≤ x i) →
        (∀ i : Fin o, 2 ^ (balancedWord o (k : ℤ) i).toNat * x (cycPerm o i) = 3 * x i + 1) →
        k = 2 * o ∧ ∀ i : Fin o, x i = 1) := by
  sorry

/-- For coprime `o ≥ 1, k ≥ 1`, `Int.natAbs (2^k - 3^o) ∣ christoffelB0 2 3 o k` holds
if and only if `(o, k) ∈ {(1, 2), (1, 1), (2, 3)}`. -/
theorem collatz_complete_signed_christoffel_3x1_classification
    (o k : ℕ) (ho : 1 ≤ o) (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k) :
    Int.natAbs ((2 : ℤ) ^ k - (3 : ℤ) ^ o) ∣ christoffelB0 2 3 o k ↔
      (o = 1 ∧ k = 2) ∨ (o = 1 ∧ k = 1) ∨ (o = 2 ∧ k = 3) := by
  sorry

/-! ### 2. Companion-Matrix Defect Determinants and Swap Exclusions -/

/-- For coprime `p ≥ 2, q ≥ 1`, coprime `o ≥ 1, k ≥ 1` with `q^o < p^k`, and any prefix-sum
defect vector `δ : Fin o → ℕ`, `gcd(p^k - q^o, ∑_r q^(o-1-r) p^(⌊r k / o⌋ + δ r))` divides
`det ((p - 1) • I + (C(o, p) - I) * ∑_r (p^(δ r) - 1) • C(o, p)^(o - 1 - (r k) % o))`. -/
theorem collatz_companion_defect_det_dvd
    {o : ℕ} (ho : 1 ≤ o) (p q k : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (hcop_pq : Nat.Coprime p q)
    (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k) (hpk : q ^ o < p ^ k)
    (δ : Fin o → ℕ) :
    (Nat.gcd (p ^ k - q ^ o)
        (∑ r : Fin o, q ^ (o - 1 - r.val) * p ^ ((r.val * k) / o + δ r)) : ℤ) ∣
      (((p : ℤ) - 1) • (1 : Matrix (Fin o) (Fin o) ℤ) +
        (companionRad o (p : ℤ) - 1) *
          ∑ r : Fin o, ((p : ℤ) ^ (δ r) - 1) • (companionRad o (p : ℤ)) ^ (o - 1 - (r.val * k) % o)).det := by
  sorry

/-- Diagonal-equilibrated Hadamard bound for polynomials in `C(o, p)` (`o ≥ 1`, `p ≥ 1`):
`|det (∑ j, c j • C(o, p)^j)|^2 ≤ (∑ j, (c j)^2 * p^(2 j / o))^o`. -/
theorem collatz_companion_circulant_equilibrated_hadamard
    {o : ℕ} (ho : 1 ≤ o) (p : ℕ) (hp : 1 ≤ p) (c : Fin o → ℤ) :
    |((∑ j : Fin o, c j • (companionRad o (p : ℤ)) ^ j.val).det : ℝ)| ^ 2 ≤
      (∑ j : Fin o, (c j : ℝ) ^ 2 * (p : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ))) ^ o := by
  sorry

/-- For `o ≥ 1` and `c : Fin o → ℤ` with odd constant term `c ⟨0, ho⟩ % 2 = 1`,
`det (∑ j, c j • C(o, 2)^j) ≠ 0`. -/
theorem collatz_mod2_defect_det_nonvanishing
    {o : ℕ} (ho : 1 ≤ o) (c : Fin o → ℤ) (hc0 : c ⟨0, ho⟩ % 2 = 1) :
    (∑ j : Fin o, c j • (companionRad o 2) ^ j.val).det ≠ 0 := by
  sorry

/-- Two-block positive-defect (`+1` on two disjoint non-adjacent rotation-rank intervals
`[a₁, b₁]` and `[a₂, b₂]` with `1 ≤ a₁ ≤ b₁`, `b₁ + 2 ≤ a₂ ≤ b₂`, `b₂ + 1 < o`) bounds for
`3x + 1` (`o ≥ 4`, `k ≥ 1`, `Nat.Coprime o k`, `3^o < 2^k`):
(1) nonvanishing of the telescoped companion determinant;
(2) divisibility implies `(2^k - 3^o)^2 ≤ (1 + 4 * 2^(2 (b₂ + 1) / o))^o`;
(3) when `2 * 3^o ≤ 2^k` and `b₂ + 1 ≤ 2 * o - k`, `2^k - 3^o` does not divide the numerator. -/
theorem collatz_two_block_linear_swap_exclusion
    {o : ℕ} (ho : 4 ≤ o) (k a₁ b₁ a₂ b₂ : ℕ) (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k)
    (hpk : 3 ^ o < 2 ^ k)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hgap : b₁ + 2 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ + 1 < o) :
    ((1 - (companionRad o 2) ^ a₁ + (companionRad o 2) ^ (b₁ + 1) -
        (companionRad o 2) ^ a₂ + (companionRad o 2) ^ (b₂ + 1)).det ≠ 0) ∧
    ((2 ^ k - 3 ^ o) ∣
      (∑ r : Fin o, 3 ^ (o - 1 - r.val) *
        2 ^ ((r.val * k) / o +
          if (a₁ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₁) ∨
             (a₂ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₂) then 1 else 0)) →
      ((2 ^ k - 3 ^ o : ℕ) : ℝ) ^ 2 ≤
        (1 + 4 * (2 : ℝ) ^ ((2 * ((b₂ + 1 : ℕ) : ℝ)) / (o : ℝ))) ^ o) ∧
    (2 * 3 ^ o ≤ 2 ^ k → b₂ + 1 ≤ 2 * o - k →
      ¬ ((2 ^ k - 3 ^ o) ∣
        (∑ r : Fin o, 3 ^ (o - 1 - r.val) *
          2 ^ ((r.val * k) / o +
            if (a₁ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₁) ∨
               (a₂ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₂) then 1 else 0)))) := by
  sorry

/-- Negative-defect (`-1` on a rotation-rank interval `[c, d]` with `1 ≤ c ≤ d`, `d + 1 < o`)
bounds for `3x + 1` (`o ≥ 2`, `k ≥ 1`, `Nat.Coprime o k`, `3^o < 2^k`; note `d + 1 < o` and
`k > o` ensure `(r * k) / o ≥ 1` whenever the indicator is `1`):
(1) nonvanishing of the complementary companion determinant;
(2) divisibility implies `(2^k - 3^o)^2 ≤ (1 + 2 * 2^(2 (o - c) / o))^o`;
(3) when `2 * 3^o ≤ 2^k` and `k - o ≤ c`, `2^k - 3^o` does not divide the numerator. -/
theorem collatz_negative_defect_linear_swap_exclusion
    {o : ℕ} (ho : 2 ≤ o) (k c d : ℕ) (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k)
    (hpk : 3 ^ o < 2 ^ k) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hdo : d + 1 < o) :
    ((1 - (companionRad o 2) ^ (d + 1 - c) + (companionRad o 2) ^ (o - c)).det ≠ 0) ∧
    ((2 ^ k - 3 ^ o) ∣
      (∑ r : Fin o, 3 ^ (o - 1 - r.val) *
        2 ^ ((r.val * k) / o - if c ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ d then 1 else 0)) →
      ((2 ^ k - 3 ^ o : ℕ) : ℝ) ^ 2 ≤
        (1 + 2 * (2 : ℝ) ^ ((2 * ((o - c : ℕ) : ℝ)) / (o : ℝ))) ^ o) ∧
    (2 * 3 ^ o ≤ 2 ^ k → k - o ≤ c →
      ¬ ((2 ^ k - 3 ^ o) ∣
        (∑ r : Fin o, 3 ^ (o - 1 - r.val) *
          2 ^ ((r.val * k) / o - if c ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ d then 1 else 0)))) := by
  sorry

/-- General `B`-block `(2, q)`-Collatz exclusion for odd `q ≥ 3`, coprime `o ≥ 2, k ≥ 1` with
`2 * q^o ≤ 2^k`, `b_max + 1 < o`, `B ≥ 1`, and `(2 * B)^o * 2^(2 * (b_max + 1)) < (q^2 - 1)^o`:
for any binary defect set `S : Fin o → Bool` whose defect matrix equals `∑ j, c j • C(o, 2)^j`
with `c 0 = 1`, `(c j)^2 ≤ 1`, `c j = 0` for `j > b_max + 1`, and at most `2 * B` nonzero terms
for `j ≥ 1`, `2^k - q^o` does not divide the perturbed numerator. -/
theorem collatz_universal_b_block_linear_swap_exclusion
    {o : ℕ} (ho : 2 ≤ o) (q k b_max B : ℕ) (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k) (hnonmin : 2 * q ^ o ≤ 2 ^ k)
    (hbmax : b_max + 1 < o) (hB : 1 ≤ B)
    (hcond : (2 * B) ^ o * 2 ^ (2 * (b_max + 1)) < (q ^ 2 - 1) ^ o)
    (S : Fin o → Bool) (c : Fin o → ℤ)
    (hmat : (1 : Matrix (Fin o) (Fin o) ℤ) +
        (companionRad o 2 - 1) *
          ∑ j : Fin o, (if S j then (1 : ℤ) else 0) • (companionRad o 2) ^ j.val =
      ∑ j : Fin o, c j • (companionRad o 2) ^ j.val)
    (hc0 : c ⟨0, Nat.lt_of_lt_of_le (by decide) ho⟩ = 1)
    (hc_bound : ∀ j : Fin o, (c j) ^ 2 ≤ 1)
    (hc_deg : ∀ j : Fin o, b_max + 1 < j.val → c j = 0)
    (hc_card : (Finset.univ.filter (fun j : Fin o => 0 < j.val ∧ c j ≠ 0)).card ≤ 2 * B) :
    ¬ ((2 ^ k - q ^ o) ∣
      (∑ r : Fin o, q ^ (o - 1 - r.val) *
        2 ^ ((r.val * k) / o +
          if S ⟨o - 1 - (r.val * k) % o,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _)
              (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) ho) Nat.zero_lt_one)⟩ then 1 else 0))) := by
  sorry

/-! ### 3. Cyclotomic Exclusions for Prime-Power `m`-Circuits and Equal-Valley 2-Circuits -/

/-- Cyclotomic exclusion for prime-power `m = p^a`-circuits (`p` prime, `a ≥ 1`,
`d = (p - 1) * p^(a-1)`) of `(p₀, q₀)`-Collatz maps (`2 ≤ p₀ < q₀`, `Nat.Coprime p₀ q₀`,
`r', s' ≥ 1`, `q₀^r' < p₀^(r' + s')`) with valley lengths `rv` (`∑ rv = p^a * r'`) and jump
excesses `sv` (`∑ sv = p^a * s'`, `sv i ≥ 1`): if `rv j + sv (j - 1)` is not `p^(a-1)`-periodic
and the cumulative spreads `(Er, Es)` satisfy
`(4 * d)^d * q₀^(2 * d * Er) * p₀^(2 * d * Es) ≤ p₀^(2 * d * r')`, then
`p₀^(p^a * (r' + s')) - q₀^(p^a * r')` does not divide the scaled circuit numerator. -/
theorem collatz_no_prime_pow_pq_general_m_circuit
    (p₀ q₀ p a r' s' : ℕ)
    (hp₀ : 2 ≤ p₀) (hpq : p₀ < q₀) (hcop : Nat.Coprime p₀ q₀)
    (hp : Nat.Prime p) (ha : 1 ≤ a) (hr' : 1 ≤ r') (hs' : 1 ≤ s')
    (hqp : q₀ ^ r' < p₀ ^ (r' + s'))
    (rv sv : Fin (p ^ a) → ℕ)
    (hsumR : ∑ i : Fin (p ^ a), rv i = p ^ a * r')
    (hsumS : ∑ i : Fin (p ^ a), sv i = p ^ a * s')
    (hsv_pos : ∀ i : Fin (p ^ a), 1 ≤ sv i)
    (hnonper : ∃ j : Fin (p ^ a),
      rv ⟨(j.val + p ^ (a - 1)) % p ^ a, Nat.mod_lt _ (pow_pos hp.pos a)⟩ +
        sv ⟨(j.val + p ^ (a - 1) + p ^ a - 1) % p ^ a, Nat.mod_lt _ (pow_pos hp.pos a)⟩ ≠
      rv j + sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ (pow_pos hp.pos a)⟩)
    (Er Es : ℕ)
    (hspreadR : ∀ i j : Fin (p ^ a),
      ((∑ u : Fin (p ^ a), if u.val < i.val then ((rv u : ℤ) - (r' : ℤ)) else 0) -
       (∑ u : Fin (p ^ a), if u.val < j.val then ((rv u : ℤ) - (r' : ℤ)) else 0)) ≤ (Er : ℤ))
    (hspreadS : ∀ i j : Fin (p ^ a),
      ((∑ u : Fin (p ^ a), if u.val < i.val then ((sv u : ℤ) - (s' : ℤ)) else 0) -
       (∑ u : Fin (p ^ a), if u.val < j.val then ((sv u : ℤ) - (s' : ℤ)) else 0)) ≤ (Es : ℤ))
    (hE : (4 * ((p - 1) * p ^ (a - 1))) ^ ((p - 1) * p ^ (a - 1)) *
        q₀ ^ (2 * ((p - 1) * p ^ (a - 1)) * Er) *
        p₀ ^ (2 * ((p - 1) * p ^ (a - 1)) * Es) ≤
      p₀ ^ (2 * ((p - 1) * p ^ (a - 1)) * r')) :
    ¬ ((p₀ ^ (p ^ a * (r' + s')) - q₀ ^ (p ^ a * r')) ∣
      ∑ j : Fin (p ^ a),
        (q₀ ^ rv j - p₀ ^ rv j) *
          q₀ ^ (p ^ a * r' - ∑ u : Fin (p ^ a), if u.val ≤ j.val then rv u else 0) *
          p₀ ^ ((∑ u : Fin (p ^ a), if u.val < j.val then rv u else 0) +
                (∑ u : Fin (p ^ a), if u.val < j.val then sv u else 0))) := by
  sorry

/-- Exact divisibility for equal-valley 2-circuits of `(p, q)`-Collatz maps (`p ≥ 2`, `q ≥ 1`,
`Nat.Coprime p q`, `r ≥ 1`, `1 ≤ s₀ ≤ s₁`, `q^(2r) < p^(2r + s₀ + s₁)`): any `M : ℕ` dividing
both `p^(2r + s₀ + s₁) - q^(2r)` and `(q^r - p^r) * (q^r + p^(r + s₀))` divides
`(p^(s₁ - s₀) - 1) * (p^(s₀ + s₁) - 1)`. For `p = 2, q = 3, s₀ < s₁`, divisibility implies
`2^(2r + s₀ + s₁) - 3^(2r) ≤ (2^(s₁ - s₀) - 1) * (2^(s₀ + s₁) - 1)`. -/
theorem collatz_equal_valley_two_circuit_divisibility
    (p q r s₀ s₁ : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (hcop_pq : Nat.Coprime p q)
    (hr : 1 ≤ r) (hs₀ : 1 ≤ s₀) (hs : s₀ ≤ s₁)
    (hpk : q ^ (2 * r) < p ^ (2 * r + s₀ + s₁)) :
    (∀ M : ℕ, (M : ℤ) ∣ ((p : ℤ) ^ (2 * r + s₀ + s₁) - (q : ℤ) ^ (2 * r)) →
      (M : ℤ) ∣ (((q : ℤ) ^ r - (p : ℤ) ^ r) * ((q : ℤ) ^ r + (p : ℤ) ^ (r + s₀))) →
      M ∣ (p ^ (s₁ - s₀) - 1) * (p ^ (s₀ + s₁) - 1)) ∧
    (p = 2 → q = 3 → s₀ < s₁ →
      (2 ^ (2 * r + s₀ + s₁) - 3 ^ (2 * r)) ∣ ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀))) →
      2 ^ (2 * r + s₀ + s₁) - 3 ^ (2 * r) ≤ (2 ^ (s₁ - s₀) - 1) * (2 ^ (s₀ + s₁) - 1)) := by
  sorry

/-- For coprime `2 ≤ p < q < p^2`, `r, m ≥ 1` with `q^(2r) < p^(2m)`, and distinct `s₀, s₁ ≥ 1`
with `2r + s₀ + s₁ = 2m`, `p^(2m) - q^(2r)` does not divide
`((q^r - p^r) / (q - p)) * (q^r + p^(r + s₀))` (exact quotient since `(q - p) ∣ (q^r - p^r)`). -/
theorem collatz_general_pq_no_even_k_equal_valley_two_circuit
    (p q r m s₀ s₁ : ℕ) (hp : 2 ≤ p) (hpq : p < q) (hqlt : q < p ^ 2)
    (hcop_pq : Nat.Coprime p q)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hpk : q ^ (2 * r) < p ^ (2 * m))
    (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (hne : s₀ ≠ s₁) (hsum : 2 * r + s₀ + s₁ = 2 * m) :
    ¬ ((p ^ (2 * m) - q ^ (2 * r)) ∣
      (((q ^ r - p ^ r) / (q - p)) * (q ^ r + p ^ (r + s₀)))) := by
  sorry

/-- For `3x + 1`, `r ≥ 1`, `2 * 3^(2r) ≤ 2^k`, and distinct `s₀, s₁ ≥ 1` with `2r + s₀ + s₁ = k`,
`2^k - 3^(2r)` does not divide `(3^r - 2^r) * (3^r + 2^(r + s₀))`. -/
theorem collatz_no_nonminimal_k_equal_valley_two_circuit
    (r k s₀ s₁ : ℕ) (hr : 1 ≤ r) (hpk : 2 * 3 ^ (2 * r) ≤ 2 ^ k)
    (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (hne : s₀ ≠ s₁) (hsum : 2 * r + s₀ + s₁ = k) :
    ¬ ((2 ^ k - 3 ^ (2 * r)) ∣ ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀)))) := by
  sorry

/-- Lower bound on `x₀` in `(2^k - 3^(2r)) * x₀ = (3^r - 2^r) * (3^r + 2^(r + s₀))`
(`r ≥ 1`, `1 ≤ s₀ < s₁`, `2r + s₀ + s₁ = k`, `3^(2r) < 2^k`):
`16^r < 3 * 9^r * x₀`, and if `s₁ = s₀ + 1` then `4^r < 6 * x₀`. -/
theorem collatz_equal_valley_two_circuit_exp_xmin_lower_bound
    (r k s₀ s₁ x₀ : ℕ) (hr : 1 ≤ r) (hs₀ : 1 ≤ s₀) (hs : s₀ < s₁)
    (hsum : 2 * r + s₀ + s₁ = k) (hpk : 3 ^ (2 * r) < 2 ^ k)
    (hcyc : (2 ^ k - 3 ^ (2 * r)) * x₀ = (3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀))) :
    (16 ^ r < 3 * 9 ^ r * x₀) ∧ (s₁ = s₀ + 1 → 4 ^ r < 6 * x₀) := by
  sorry

end CollatzAlgebraicCycleObstructions

end
