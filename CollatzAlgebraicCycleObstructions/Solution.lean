module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

@[expose] public section

namespace CollatzAlgebraicCycleObstructions

/-- The cyclic shift permutation `i ↦ (i + 1) mod o` on `Fin o`. -/
def cycPerm (o : ℕ) : Equiv.Perm (Fin o) := finRotate o

/-- Balanced (Christoffel) integer word of length `o` and sum `k`:
`a_j = ⌊(j + 1) k / o⌋ - ⌊j k / o⌋`. -/
def balancedWord (o : ℕ) (k : ℤ) (j : Fin o) : ℤ :=
  ((j.val + 1 : ℤ) * k) / (o : ℤ) - ((j.val : ℤ) * k) / (o : ℤ)


/-! ### Pillar 1: Stern–Brocot Rigidity & Complete Christoffel Cycle Classification -/

/-- Closed-form Christoffel cycle numerator `B_0(p, q, o, k) = ∑_{r=0}^{o-1} q^{o - 1 - r} p^{⌊r k / o⌋}`. -/
def christoffelB0 (p q o k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range o, q ^ (o - 1 - r) * p ^ ((r * k) / o)

/-- Exact Stern–Brocot mediant recurrence for `christoffelB0` on any Farey-adjacent pair `k₂ * o₁ = k₁ * o₂ + 1`. -/
private lemma christoffelB0_mediant
    (p q o₁ k₁ o₂ k₂ : ℕ) (ho₁ : 1 ≤ o₁) (ho₂ : 1 ≤ o₂)
    (hfarey : k₂ * o₁ = k₁ * o₂ + 1) :
    christoffelB0 p q (o₁ + o₂) (k₁ + k₂) =
      q ^ o₂ * christoffelB0 p q o₁ k₁ + p ^ k₁ * christoffelB0 p q o₂ k₂ := by
  unfold christoffelB0
  rw [Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro r hr
    have hrlt : r < o₁ := Finset.mem_range.mp hr
    have hdiv : (r * (k₁ + k₂)) / (o₁ + o₂) = (r * k₁) / o₁ := by
      set qr := (r * k₁) / o₁
      set rem := (r * k₁) % o₁
      have hrem_lt : rem < o₁ := Nat.mod_lt _ (by omega)
      have hrk1 : r * k₁ = o₁ * qr + rem := (Nat.div_add_mod (r * k₁) o₁).symm
      have hmul : o₁ * (r * (k₁ + k₂)) = o₁ * ((o₁ + o₂) * qr) + rem * (o₁ + o₂) + r := by
        have h1 : o₁ * (r * k₂) = r * (k₂ * o₁) := by ring
        have h2 : o₁ * (r * k₁) = o₁ * (o₁ * qr + rem) := by rw [hrk1]
        nlinarith [hfarey]
      have hlo : qr * (o₁ + o₂) ≤ r * (k₁ + k₂) := by nlinarith
      have hhi : r * (k₁ + k₂) < (qr + 1) * (o₁ + o₂) := by nlinarith
      exact Nat.div_eq_of_lt_le hlo hhi
    have hpow_q : q ^ (o₁ + o₂ - 1 - r) = q ^ o₂ * q ^ (o₁ - 1 - r) := by
      rw [← pow_add]; congr 1; omega
    rw [hdiv, hpow_q]; ring
  · apply Finset.sum_congr rfl; intro s hs
    have hslt : s < o₂ := Finset.mem_range.mp hs
    have hdiv : ((o₁ + s) * (k₁ + k₂)) / (o₁ + o₂) = k₁ + (s * k₂) / o₂ := by
      set qs := (s * k₂) / o₂
      set rem := (s * k₂) % o₂
      have hrem_lt : rem < o₂ := Nat.mod_lt _ (by omega)
      have hsk2 : s * k₂ = o₂ * qs + rem := (Nat.div_add_mod (s * k₂) o₂).symm
      have hmul : o₂ * ((o₁ + s) * (k₁ + k₂)) + s =
          o₂ * ((o₁ + o₂) * (k₁ + qs)) + rem * (o₁ + o₂) + o₂ := by
        nlinarith [hfarey]
      have hlo : (k₁ + qs) * (o₁ + o₂) ≤ (o₁ + s) * (k₁ + k₂) := by nlinarith
      have hhi : (o₁ + s) * (k₁ + k₂) < (k₁ + qs + 1) * (o₁ + o₂) := by nlinarith
      exact Nat.div_eq_of_lt_le hlo hhi
    have hsub_q : o₁ + o₂ - 1 - (o₁ + s) = o₂ - 1 - s := by omega
    rw [hdiv, hsub_q, pow_add]; ring

/-- **Stern–Brocot Bilinear Recurrence & `2 × 2` Determinant Identity for Christoffel `(p, q)`-Collatz Numerators:** -/
theorem collatz_christoffel_stern_brocot_determinant
    (p q o₁ k₁ o₂ k₂ : ℕ) (_hp : 1 ≤ p) (ho₁ : 1 ≤ o₁) (ho₂ : 1 ≤ o₂)
    (hfarey : k₂ * o₁ = k₁ * o₂ + 1) :
    christoffelB0 p q (o₁ + o₂) (k₁ + k₂) =
      q ^ o₂ * christoffelB0 p q o₁ k₁ + p ^ k₁ * christoffelB0 p q o₂ k₂ ∧
    ∃ a b : ℕ,
      (christoffelB0 p q o₁ k₁ : ℤ) * ((p : ℤ) ^ k₂ - (q : ℤ) ^ o₂) -
        (christoffelB0 p q o₂ k₂ : ℤ) * ((p : ℤ) ^ k₁ - (q : ℤ) ^ o₁) =
      ((p : ℤ) - 1) * (p : ℤ) ^ a * (q : ℤ) ^ b := by
  refine ⟨christoffelB0_mediant p q o₁ k₁ o₂ k₂ ho₁ ho₂ hfarey, ?_⟩
  -- Strong induction on N = o₁ + o₂
  suffices hmain : ∀ N : ℕ, ∀ o₁ k₁ o₂ k₂ : ℕ, o₁ + o₂ = N → 1 ≤ o₁ → 1 ≤ o₂ →
      k₂ * o₁ = k₁ * o₂ + 1 →
      ∃ a b : ℕ,
        (christoffelB0 p q o₁ k₁ : ℤ) * ((p : ℤ) ^ k₂ - (q : ℤ) ^ o₂) -
          (christoffelB0 p q o₂ k₂ : ℤ) * ((p : ℤ) ^ k₁ - (q : ℤ) ^ o₁) =
        ((p : ℤ) - 1) * (p : ℤ) ^ a * (q : ℤ) ^ b by
    exact hmain (o₁ + o₂) o₁ k₁ o₂ k₂ rfl ho₁ ho₂ hfarey
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro o₁ k₁ o₂ k₂ hN ho₁ ho₂ hfarey
    by_cases hlt : o₁ < o₂
    · -- Left child: (o₁, k₁) and (o₂ - o₁, k₂ - k₁) have mediant (o₂, k₂)
      have hk_le : k₁ ≤ k₂ := by
        by_contra hgt; push Not at hgt
        have : k₂ * o₁ < k₁ * o₂ := by nlinarith
        omega
      set o₂' := o₂ - o₁
      set k₂' := k₂ - k₁
      have ho₂' : 1 ≤ o₂' := by omega
      have hfarey' : k₂' * o₁ = k₁ * o₂' + 1 := by
        have h1 : o₁ + o₂' = o₂ := by omega
        have h2 : k₁ + k₂' = k₂ := by omega
        nlinarith
      obtain ⟨a, b, hab⟩ := ih (o₁ + o₂') (by omega) o₁ k₁ o₂' k₂' rfl ho₁ ho₂' hfarey'
      have hmed := christoffelB0_mediant p q o₁ k₁ o₂' k₂' ho₁ ho₂' hfarey'
      have ho_eq : o₁ + o₂' = o₂ := by omega
      have hk_eq : k₁ + k₂' = k₂ := by omega
      rw [ho_eq, hk_eq] at hmed
      refine ⟨a + k₁, b, ?_⟩
      have hD_med : (p : ℤ) ^ k₂ - (q : ℤ) ^ o₂ =
          (q : ℤ) ^ o₂' * ((p : ℤ) ^ k₁ - (q : ℤ) ^ o₁) +
          (p : ℤ) ^ k₁ * ((p : ℤ) ^ k₂' - (q : ℤ) ^ o₂') := by
        rw [← ho_eq, ← hk_eq, pow_add, pow_add]; ring
      have hB_med : (christoffelB0 p q o₂ k₂ : ℤ) =
          (q : ℤ) ^ o₂' * (christoffelB0 p q o₁ k₁ : ℤ) +
          (p : ℤ) ^ k₁ * (christoffelB0 p q o₂' k₂' : ℤ) := by exact_mod_cast hmed
      rw [hD_med, hB_med, pow_add]
      linear_combination (p : ℤ) ^ k₁ * hab
    · by_cases hgt : o₂ < o₁
      · -- Right child: (o₁ - o₂, k₁ - k₂) and (o₂, k₂) have mediant (o₁, k₁)
        have hk2_pos : 1 ≤ k₂ := by
          by_contra hk0; have : k₂ = 0 := by omega
          rw [this, zero_mul] at hfarey; omega
        have hk_le : k₂ ≤ k₁ := by nlinarith
        set o₁' := o₁ - o₂
        set k₁' := k₁ - k₂
        have ho₁' : 1 ≤ o₁' := by omega
        have hfarey' : k₂ * o₁' = k₁' * o₂ + 1 := by
          have h1 : o₁' + o₂ = o₁ := by omega
          have h2 : k₁' + k₂ = k₁ := by omega
          nlinarith
        obtain ⟨a, b, hab⟩ := ih (o₁' + o₂) (by omega) o₁' k₁' o₂ k₂ rfl ho₁' ho₂ hfarey'
        have hmed := christoffelB0_mediant p q o₁' k₁' o₂ k₂ ho₁' ho₂ hfarey'
        have ho_eq : o₁' + o₂ = o₁ := by omega
        have hk_eq : k₁' + k₂ = k₁ := by omega
        rw [ho_eq, hk_eq] at hmed
        refine ⟨a, b + o₂, ?_⟩
        have hD_med : (p : ℤ) ^ k₁ - (q : ℤ) ^ o₁ =
            (q : ℤ) ^ o₂ * ((p : ℤ) ^ k₁' - (q : ℤ) ^ o₁') +
            (p : ℤ) ^ k₁' * ((p : ℤ) ^ k₂ - (q : ℤ) ^ o₂) := by
          rw [← ho_eq, ← hk_eq, pow_add, pow_add]; ring
        have hB_med : (christoffelB0 p q o₁ k₁ : ℤ) =
            (q : ℤ) ^ o₂ * (christoffelB0 p q o₁' k₁' : ℤ) +
            (p : ℤ) ^ k₁' * (christoffelB0 p q o₂ k₂ : ℤ) := by exact_mod_cast hmed
        rw [hD_med, hB_med, pow_add]
        linear_combination (q : ℤ) ^ o₂ * hab
      · -- Base case: o₁ = o₂, so o₁ = 1, o₂ = 1, k₂ = k₁ + 1
        have hoeq : o₁ = o₂ := by omega
        have ho1_eq : o₁ = 1 := by
          have hdvd : o₁ ∣ 1 := by
            have h1 : (k₂ - k₁) * o₁ = 1 := by
              rw [hoeq] at hfarey ⊢
              have hk_le : k₁ ≤ k₂ := by nlinarith
              rw [Nat.sub_mul]; omega
            exact ⟨k₂ - k₁, by linarith⟩
          exact Nat.dvd_one.mp hdvd
        have ho2_eq : o₂ = 1 := by omega
        have hk2_eq : k₂ = k₁ + 1 := by rw [ho1_eq, ho2_eq] at hfarey; omega
        subst ho1_eq; subst ho2_eq; subst hk2_eq
        refine ⟨k₁, 0, ?_⟩
        simp only [christoffelB0, Finset.range_one, Finset.sum_singleton, zero_mul, Nat.zero_div,
            Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul, pow_succ]
        ring

/-- **Universal Christoffel Coprimality / Denominator Rigidity Theorem:** -/
theorem collatz_christoffel_universal_gcd_rigidity
    (p q o k : ℕ) (_hp : 2 ≤ p) (_hq : 1 ≤ q) (hcop_pq : Nat.Coprime p q)
    (ho : 1 ≤ o) (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k) (hpk : q ^ o < p ^ k) :
    Nat.gcd (p ^ k - q ^ o) (christoffelB0 p q o k) ∣ (p - 1) := by
  -- Construct a Farey right neighbor (o₂, k₂) with o₂ ≥ 1 and k₂ * o = k * o₂ + 1
  have hex_farey : ∃ o₂ k₂ : ℕ, 1 ≤ o₂ ∧ k₂ * o = k * o₂ + 1 := by
    by_cases ho1 : o = 1
    · exact ⟨1, k + 1, le_rfl, by rw [ho1]; ring⟩
    · have ho_ge2 : 2 ≤ o := by omega
      -- Since gcd(o, k) = 1, Bezout gives u, v : ℤ with u * o + v * k = 1, so (-v % o) * k ≡ -1 (mod o)
      have hbez := Int.gcd_eq_gcd_ab (o : ℤ) (k : ℤ)
      have hgcd1 : Int.gcd (o : ℤ) (k : ℤ) = 1 := by exact_mod_cast Nat.coprime_iff_gcd_eq_one.mp hcop_ok
      rw [hgcd1] at hbez
      set o₂_z : ℤ := (-Int.gcdB (o : ℤ) (k : ℤ)) % (o : ℤ)
      have ho_z_pos : (0 : ℤ) < (o : ℤ) := by omega
      have ho₂_nn : 0 ≤ o₂_z := Int.emod_nonneg _ (ne_of_gt ho_z_pos)
      have ho₂_lt : o₂_z < (o : ℤ) := Int.emod_lt_of_pos _ ho_z_pos
      have hdvd_z : (o : ℤ) ∣ ((k : ℤ) * o₂_z + 1) := by
        have hmod : o₂_z ≡ -Int.gcdB (o : ℤ) (k : ℤ) [ZMOD (o : ℤ)] := Int.mod_modEq _ _
        have h1 : (k : ℤ) * o₂_z + 1 ≡ (k : ℤ) * (-Int.gcdB (o : ℤ) (k : ℤ)) + 1 [ZMOD (o : ℤ)] :=
          (hmod.mul_left (k : ℤ)).add_right 1
        have h2 : (k : ℤ) * (-Int.gcdB (o : ℤ) (k : ℤ)) + 1 = (o : ℤ) * Int.gcdA (o : ℤ) (k : ℤ) := by
          push_cast at hbez; linarith
        rw [h2] at h1
        have h3 : (o : ℤ) * Int.gcdA (o : ℤ) (k : ℤ) ≡ 0 [ZMOD (o : ℤ)] :=
          Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
        exact Int.modEq_zero_iff_dvd.mp (h1.trans h3)
      have ho₂_pos : 1 ≤ o₂_z.toNat := by
        by_contra h0
        have hz : o₂_z = 0 := by omega
        rw [hz, mul_zero, zero_add] at hdvd_z
        have h1 : o ∣ 1 := by exact_mod_cast hdvd_z
        have := Nat.dvd_one.mp h1; omega
      obtain ⟨k₂_z, hk₂_eq⟩ := hdvd_z
      have hk₂_nn : 0 ≤ k₂_z := by nlinarith
      refine ⟨o₂_z.toNat, k₂_z.toNat, ho₂_pos, ?_⟩
      have : ((k₂_z.toNat : ℤ) * (o : ℤ)) = (k : ℤ) * (o₂_z.toNat : ℤ) + 1 := by
        rw [Int.toNat_of_nonneg hk₂_nn, Int.toNat_of_nonneg ho₂_nn]; linarith
      exact_mod_cast this
  obtain ⟨o₂, k₂, ho₂, hfarey⟩ := hex_farey
  obtain ⟨_, a, b, hdet⟩ := collatz_christoffel_stern_brocot_determinant p q o k o₂ k₂ (by omega) ho ho₂ hfarey
  set D := p ^ k - q ^ o
  set g := Nat.gcd D (christoffelB0 p q o k)
  have hg_D : g ∣ D := Nat.gcd_dvd_left _ _
  have hg_B : g ∣ christoffelB0 p q o k := Nat.gcd_dvd_right _ _
  -- g divides (p - 1) * p^a * q^b in ℤ, hence in ℕ
  have hg_dvd_prod : g ∣ (p - 1) * p ^ a * q ^ b := by
    have hg_z_D : (g : ℤ) ∣ ((p : ℤ) ^ k - (q : ℤ) ^ o) := by
      have hcast : ((D : ℕ) : ℤ) = (p : ℤ) ^ k - (q : ℤ) ^ o := by
        dsimp only [D]; rw [Nat.cast_sub (le_of_lt hpk)]; push_cast; rfl
      rw [← hcast]; exact Int.natCast_dvd_natCast.mpr hg_D
    have hg_z_B : (g : ℤ) ∣ (christoffelB0 p q o k : ℤ) := Int.natCast_dvd_natCast.mpr hg_B
    have hg_z_rhs : (g : ℤ) ∣ ((p : ℤ) - 1) * (p : ℤ) ^ a * (q : ℤ) ^ b := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_left hg_z_B _) (dvd_mul_of_dvd_right hg_z_D _)
    have hcast_rhs : (((p - 1) * p ^ a * q ^ b : ℕ) : ℤ) = ((p : ℤ) - 1) * (p : ℤ) ^ a * (q : ℤ) ^ b := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
    rw [← hcast_rhs] at hg_z_rhs
    exact Int.natCast_dvd_natCast.mp hg_z_rhs
  -- g is coprime to p and q (since g ∣ p^k - q^o and gcd(p, q) = 1)
  have hcop_p_D : Nat.Coprime p D := by
    apply Nat.coprime_of_dvd'
    intro r hr hrp hrD
    have hrpk : r ∣ p ^ k := dvd_pow hrp (by omega)
    have hrqo : r ∣ q ^ o := by
      have hadd : D + q ^ o = p ^ k := Nat.sub_add_cancel (le_of_lt hpk)
      exact (Nat.dvd_add_right hrD).mp (hadd ▸ hrpk)
    have hrq : r ∣ q := hr.dvd_of_dvd_pow hrqo
    have h1 := Nat.dvd_gcd hrp hrq
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop_pq] at h1; exact h1
  have hcop_q_D : Nat.Coprime q D := by
    apply Nat.coprime_of_dvd'
    intro r hr hrq hrD
    have hrqo : r ∣ q ^ o := dvd_pow hrq (by omega)
    have hrpk : r ∣ p ^ k := by
      have hadd : D + q ^ o = p ^ k := Nat.sub_add_cancel (le_of_lt hpk)
      exact hadd ▸ dvd_add hrD hrqo
    have hrp : r ∣ p := hr.dvd_of_dvd_pow hrpk
    have h1 := Nat.dvd_gcd hrp hrq
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop_pq] at h1; exact h1
  have hcop_g_q : Nat.Coprime g (q ^ b) :=
    (Nat.Coprime.coprime_dvd_left hg_D hcop_q_D.symm).pow_right b
  have hcop_g_p : Nat.Coprime g (p ^ a) :=
    (Nat.Coprime.coprime_dvd_left hg_D hcop_p_D.symm).pow_right a
  have hg1 : g ∣ (p - 1) * p ^ a := hcop_g_q.dvd_of_dvd_mul_right hg_dvd_prod
  exact hcop_g_p.dvd_of_dvd_mul_right hg1


/-- Pure-`ℕ` induction: any positive integer Christoffel `(2, q)`-Collatz cycle satisfies
`q ^ o < 2 ^ k` and `(2 ^ k - q ^ o) * x 0 = christoffelB0 2 q o k`. -/
private lemma christoffel_nat_cycle_eq_B0
    {o : ℕ} (ho : 1 ≤ o) (q k : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (x : Fin o → ℕ) (hx_ge1 : ∀ i : Fin o, 1 ≤ x i)
    (hcyc : ∀ i : Fin o, 2 ^ (balancedWord o (k : ℤ) i).toNat * x (cycPerm o i) = q * x i + 1) :
    q ^ o < 2 ^ k ∧ (2 ^ k - q ^ o) * x ⟨0, ho⟩ = christoffelB0 2 q o k := by
  have ho0 : 0 < o := ho
  have hstep : ∀ t : ℕ, t ≤ o →
      2 ^ ((t * k) / o) * x ⟨t % o, Nat.mod_lt _ ho0⟩ =
        q ^ t * x ⟨0, ho0⟩ +
          ∑ r ∈ Finset.range t, q ^ (t - 1 - r) * 2 ^ ((r * k) / o) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < o := ht
      have hih := ih (by omega)
      set i : Fin o := ⟨t, ht_lt⟩
      have hi_mod : (⟨t % o, Nat.mod_lt _ ho0⟩ : Fin o) = i :=
        Fin.ext (Nat.mod_eq_of_lt ht_lt)
      rw [hi_mod] at hih
      have hcyc_i : cycPerm o i = ⟨(t + 1) % o, Nat.mod_lt _ ho0⟩ := by
        unfold cycPerm
        apply Fin.ext
        change (finRotate o i).val = (t + 1) % o
        by_cases ho1 : o = 1
        · subst ho1; omega
        · have : NeZero o := ⟨by omega⟩
          rw [finRotate_apply, Fin.val_add]
          have h1 : (1 : Fin o).val = 1 := by
            simp [Nat.mod_eq_of_lt (show 1 < o by omega)]
          rw [h1]
      have hbw_i : (balancedWord o (k : ℤ) i).toNat = ((t + 1) * k) / o - (t * k) / o := by
        unfold balancedWord
        dsimp [i]
        have h1 : (((t : ℤ) + 1) * (k : ℤ)) / (o : ℤ) = ((((t + 1) * k) / o : ℕ) : ℤ) := by
          push_cast; rfl
        have h2 : ((t : ℤ) * (k : ℤ)) / (o : ℤ) = (((t * k) / o : ℕ) : ℤ) := by
          push_cast; rfl
        rw [h1, h2]
        have hle : (t * k) / o ≤ ((t + 1) * k) / o := Nat.div_le_div_right (by nlinarith)
        omega
      have hdiv_le : (t * k) / o ≤ ((t + 1) * k) / o := Nat.div_le_div_right (by nlinarith)
      have hmul := congrArg (fun m => 2 ^ ((t * k) / o) * m) (hcyc i)
      rw [hcyc_i, hbw_i] at hmul
      have hlhs : 2 ^ ((t * k) / o) * (2 ^ (((t + 1) * k) / o - (t * k) / o) *
          x ⟨(t + 1) % o, Nat.mod_lt _ ho0⟩) =
          2 ^ (((t + 1) * k) / o) * x ⟨(t + 1) % o, Nat.mod_lt _ ho0⟩ := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hdiv_le]
      rw [hlhs] at hmul
      rw [hmul]
      have hrhs1 : 2 ^ ((t * k) / o) * (q * x i + 1) =
          q * (2 ^ ((t * k) / o) * x i) + 2 ^ ((t * k) / o) := by ring
      rw [hrhs1, hih, mul_add, Finset.mul_sum, Finset.sum_range_succ]
      have hsum_eq : ∑ r ∈ Finset.range t, q * (q ^ (t - 1 - r) * 2 ^ ((r * k) / o)) =
          ∑ r ∈ Finset.range t, q ^ (t - r) * 2 ^ ((r * k) / o) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrt : r < t := Finset.mem_range.mp hr
        have hexp : t - r = t - 1 - r + 1 := by omega
        rw [hexp, pow_succ]; ring
      rw [hsum_eq]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
      ring
  have ho_eq := hstep o (le_refl o)
  have hmod0 : (⟨o % o, Nat.mod_lt _ ho0⟩ : Fin o) = ⟨0, ho0⟩ := Fin.ext (Nat.mod_self o)
  rw [Nat.mul_div_cancel_left k ho0, hmod0] at ho_eq
  have hB0 : ∑ r ∈ Finset.range o, q ^ (o - 1 - r) * 2 ^ ((r * k) / o) = christoffelB0 2 q o k := rfl
  rw [hB0] at ho_eq
  have hB0_pos : 0 < christoffelB0 2 q o k := by
    unfold christoffelB0
    have hmem : (0 : ℕ) ∈ Finset.range o := Finset.mem_range.mpr ho0
    have hle := Finset.single_le_sum (f := fun r : ℕ => q ^ (o - 1 - r) * 2 ^ ((r * k) / o))
      (fun _ _ => Nat.zero_le _) hmem
    have h0 : 1 ≤ q ^ (o - 1 - 0) * 2 ^ ((0 * k) / o) := by
      simp only [Nat.sub_zero, zero_mul, Nat.zero_div, pow_zero, mul_one]
      exact Nat.one_le_pow _ _ hq
    omega
  have hx0_pos : 0 < x ⟨0, ho0⟩ := hx_ge1 ⟨0, ho0⟩
  have hlt : q ^ o < 2 ^ k := by
    by_contra h
    push Not at h
    have h1 : 2 ^ k * x ⟨0, ho0⟩ ≤ q ^ o * x ⟨0, ho0⟩ := Nat.mul_le_mul_right _ h
    omega
  refine ⟨hlt, ?_⟩
  rw [Nat.sub_mul]
  omega


/-- **Unconditional Non-Existence of All Nontrivial Positive Integer Christoffel `(2, q)`-Collatz Cycles (Every Odd `q ≥ 3`):** -/
theorem collatz_no_nontrivial_integer_christoffel_cycle :
    (∀ (q o k : ℕ), 3 ≤ q → q % 2 = 1 → 2 ≤ o → 1 ≤ k → Nat.Coprime o k →
      ¬ ∃ x : Fin o → ℕ, (∀ i : Fin o, 1 ≤ x i) ∧
        ∀ i : Fin o, 2 ^ (balancedWord o (k : ℤ) i).toNat * x (cycPerm o i) = q * x i + 1) ∧
    (∀ (o k : ℕ), 1 ≤ o → 1 ≤ k →
      ∀ x : Fin o → ℕ, (∀ i : Fin o, 1 ≤ x i) →
        (∀ i : Fin o, 2 ^ (balancedWord o (k : ℤ) i).toNat * x (cycPerm o i) = 3 * x i + 1) →
        k = 2 * o ∧ ∀ i : Fin o, x i = 1) := by
  -- Part 1: EVERY odd q ≥ 3 (no mod-8 restriction!) and primitive o ≥ 2
  have hpart1 : ∀ (q o k : ℕ), 3 ≤ q → q % 2 = 1 → 2 ≤ o → 1 ≤ k → Nat.Coprime o k →
      ¬ ∃ x : Fin o → ℕ, (∀ i : Fin o, 1 ≤ x i) ∧
        ∀ i : Fin o, 2 ^ (balancedWord o (k : ℤ) i).toNat * x (cycPerm o i) = q * x i + 1 := by
    intro q o k hq3 hqodd ho2 hk1 hcop_ok ⟨x, hx1, hcyc⟩
    have hcop_2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)
    obtain ⟨hpk, hres⟩ := christoffel_nat_cycle_eq_B0 (by omega : 1 ≤ o) q k (by omega) hk1 x hx1 hcyc
    have hdvd : (2 ^ k - q ^ o) ∣ christoffelB0 2 q o k := ⟨x ⟨0, by omega⟩, hres.symm⟩
    have hgcd_eq : Nat.gcd (2 ^ k - q ^ o) (christoffelB0 2 q o k) = 2 ^ k - q ^ o :=
      Nat.gcd_eq_left hdvd
    have hrig := collatz_christoffel_universal_gcd_rigidity 2 q o k le_rfl (by omega) hcop_2q (by omega) hk1 hcop_ok hpk
    rw [hgcd_eq] at hrig
    have hD1 : 2 ^ k - q ^ o = 1 := Nat.dvd_one.mp hrig
    have h2k_eq : 2 ^ k = q ^ o + 1 := by omega
    have hqo_ge9 : 9 ≤ q ^ o := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
        _ ≤ q ^ o := Nat.pow_le_pow_right (by omega) ho2
    by_cases hoev : o % 2 = 0
    · -- Even o = 2m: q^(2m) ≡ 1 (mod 4) ⟹ 2^k = q^o + 1 ≡ 2 (mod 4), contradicting k ≥ 4 (4 ∣ 2^k)!
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt; have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega); omega
      have h4_dvd : 4 ∣ q ^ o + 1 := by
        rw [← h2k_eq]; simpa using (Nat.pow_dvd_pow 2 hk_ge2)
      obtain ⟨m, hm⟩ : ∃ m, o = 2 * m := ⟨o / 2, by omega⟩
      have hq2_mod4 : (q ^ 2) % 4 = 1 := by
        have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rw [sq, Nat.mul_mod]; rcases hq4 with h | h <;> rw [h]
      have hqo_mod4 : q ^ o % 4 = 1 := by
        rw [hm, pow_mul]
        clear hm
        induction m with
        | zero => norm_num
        | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hq2_mod4]
      have h0 : (q ^ o + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4_dvd
      omega
    · -- Odd o ≥ 3: 2^k = q^o + 1 = (q + 1) * S where S = ∑_{j<o} (-1)^j q^j is an odd integer > 1 dividing 2^k!
      have ho_ge3 : 3 ≤ o := by omega
      -- Write S_z = ∑_{j<o} (-1)^j q^j in ℤ, prove (q + 1) * S_z = q^o + 1, S_z > 1, and S_z is odd!
      let Sz : ℤ := ∑ j ∈ Finset.range o, (-1 : ℤ) ^ j * (q : ℤ) ^ j
      have hfac : ((q : ℤ) + 1) * Sz = (q : ℤ) ^ o + 1 := by
        dsimp only [Sz]
        have h1 := geom_sum_mul (-(q : ℤ)) o
        have hsum_eq : ∑ j ∈ Finset.range o, (-(q : ℤ)) ^ j = ∑ j ∈ Finset.range o, (-1 : ℤ) ^ j * (q : ℤ) ^ j :=
          Finset.sum_congr rfl (fun j _ => by rw [neg_eq_neg_one_mul, mul_pow])
        have hodd_pow : (-(q : ℤ)) ^ o = -((q : ℤ) ^ o) := by
          rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]; ring
        rw [hsum_eq, hodd_pow] at h1
        linarith
      have hSz_gt1 : 1 < Sz := by
        have hq3_z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
        have hqo_gt : (q : ℤ) + 1 < (q : ℤ) ^ o + 1 := by
          have h1 : (q : ℤ) ^ 1 < (q : ℤ) ^ o := pow_lt_pow_right₀ (by linarith) (by omega)
          rw [pow_one] at h1; linarith
        nlinarith
      have hSz_odd : Sz % 2 = 1 := by
        have hq_mod : (q : ℤ) % 2 = 1 := by exact_mod_cast hqodd
        have hqp : ∀ j : ℕ, (q : ℤ) ^ j % 2 = 1 := by
          intro j
          induction j with
          | zero => norm_num
          | succ n ih => rw [pow_succ, Int.mul_emod, ih, hq_mod]; norm_num
        have htm : ∀ m : ℕ, ((-1 : ℤ) ^ m * (q : ℤ) ^ m) % 2 = 1 := by
          intro m
          rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · rw [Even.neg_one_pow ⟨t, rfl⟩, one_mul]; exact hqp (t + t)
          · rw [Odd.neg_one_pow ⟨t, rfl⟩, neg_one_mul]; have := hqp (2 * t + 1); omega
        dsimp only [Sz]
        have hmod_sum : ∀ n : ℕ, (∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (q : ℤ) ^ j) % 2 = (n : ℤ) % 2 := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Int.add_emod, ih, htm m]
            push_cast; omega
        rw [hmod_sum o]; omega
      -- S := Sz.toNat > 1 is odd and divides 2^k, contradiction!
      set S : ℕ := Sz.toNat
      have hS_eq : (S : ℤ) = Sz := Int.toNat_of_nonneg (by linarith)
      have hS_gt1 : 1 < S := by omega
      have hS_odd : S % 2 = 1 := by omega
      have hS_dvd : S ∣ 2 ^ k := by
        have hfac_nat : (q + 1) * S = 2 ^ k := by
          have : (((q + 1) * S : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) := by
            push_cast; rw [hS_eq, hfac]; exact_mod_cast h2k_eq.symm
          exact_mod_cast this
        exact ⟨q + 1, by linarith⟩
      have hcop_S2 : Nat.Coprime S (2 ^ k) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hS_odd)).pow_right k
      have hS1 : S = 1 := Nat.dvd_one.mp (hcop_S2.dvd_of_dvd_mul_left (by simpa using hS_dvd))
      omega
  refine ⟨hpart1, ?_⟩
  -- Part 2: Classical 3x + 1 for ALL o ≥ 1, k ≥ 1 (no coprimality assumption!)
  intro o k ho1 hk1 x hx1 hcyc
  set d := Nat.gcd o k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k ho1
  set o' := o / d
  set k' := k / d
  have ho_eq : o = d * o' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left o k)).symm
  have hk_eq : k = d * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right o k)).symm
  have ho'_pos : 1 ≤ o' :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at ho_eq; omega)
  have hk'_pos : 1 ≤ k' :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hk_eq; omega)
  have hcop' : Nat.Coprime o' k' := Nat.coprime_div_gcd_div_gcd hd_pos
  -- Reduce to primitive Christoffel (o', k'): B_0(2, 3, d * o', d * k') / (2^(d*k') - 3^(d*o')) = B_0(2, 3, o', k') / (2^k' - 3^o')
  obtain ⟨hpk, hres⟩ := christoffel_nat_cycle_eq_B0 ho1 3 k (by omega) hk1 x hx1 hcyc
  have hpk' : 3 ^ o' < 2 ^ k' := by
    by_contra hle; push Not at hle
    have hpow : (2 ^ k') ^ d ≤ (3 ^ o') ^ d := Nat.pow_le_pow_left hle d
    rw [← pow_mul, ← pow_mul, mul_comm k' d, mul_comm o' d, ← ho_eq, ← hk_eq] at hpow
    omega
  -- Prove exact factorization: (2^k' - 3^o') * B_0(2, 3, o, k) = (2^k - 3^o) * B_0(2, 3, o', k')
  have hB_scale : (2 ^ k' - 3 ^ o') * christoffelB0 2 3 o k =
      (2 ^ k - 3 ^ o) * christoffelB0 2 3 o' k' := by
    -- Split range (d * o') into blocks r = t * o' + u (t < d, u < o')
    have hB_block : christoffelB0 2 3 o k =
        (∑ t ∈ Finset.range d, (3 ^ o') ^ (d - 1 - t) * (2 ^ k') ^ t) * christoffelB0 2 3 o' k' := by
      unfold christoffelB0
      rw [ho_eq, Finset.sum_mul]
      have hsplit : ∀ m : ℕ, m ≤ d →
          ∑ r ∈ Finset.range (m * o'), 3 ^ (d * o' - 1 - r) * 2 ^ ((r * k) / (d * o')) =
          ∑ t ∈ Finset.range m, (3 ^ o') ^ (d - 1 - t) * (2 ^ k') ^ t *
            ∑ u ∈ Finset.range o', 3 ^ (o' - 1 - u) * 2 ^ ((u * k') / o') := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ n ih =>
          intro hnd
          rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih (by omega)]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u hu
          have hult : u < o' := Finset.mem_range.mp hu
          have hdiv_u : ((n * o' + u) * k) / (d * o') = n * k' + (u * k') / o' := by
            rw [hk_eq]
            have h1 : (n * o' + u) * (d * k') = (d * o') * (n * k') + d * (u * k') := by ring
            rw [h1, Nat.mul_add_div (by nlinarith), Nat.mul_div_mul_left _ _ hd_pos]
          have hpow3 : 3 ^ (d * o' - 1 - (n * o' + u)) = (3 ^ o') ^ (d - 1 - n) * 3 ^ (o' - 1 - u) := by
            rw [← pow_mul, ← pow_add]; congr 1
            have hn_lt : n < d := by omega
            have hmul_sub : o' * (d - 1 - n) = d * o' - o' - n * o' := by
              rw [mul_comm, Nat.sub_mul, Nat.sub_mul, one_mul]
            have hge : o' + n * o' ≤ d * o' := by nlinarith
            omega
          rw [hdiv_u, hpow3, pow_add, ← pow_mul, mul_comm n k']; ring
      exact hsplit d le_rfl
    -- Wait: let's prove hB_block cleanly with `hm : m ≤ d`!
    rw [hB_block, ← mul_assoc]
    congr 1
    -- Geometric series: (2^k' - 3^o') * ∑_{t < d} (3^o')^(d-1-t) * (2^k')^t = (2^k')^d - (3^o')^d = 2^k - 3^o
    have hZ : ((2 ^ k' - 3 ^ o' : ℕ) : ℤ) * ((∑ t ∈ Finset.range d, (3 ^ o') ^ (d - 1 - t) * (2 ^ k') ^ t : ℕ) : ℤ) =
        ((2 ^ k - 3 ^ o : ℕ) : ℤ) := by
      have hgs := geom_sum₂_mul ((2 ^ k' : ℕ) : ℤ) ((3 ^ o' : ℕ) : ℤ) d
      have hcomm : ∑ t ∈ Finset.range d, ((2 ^ k' : ℕ) : ℤ) ^ t * ((3 ^ o' : ℕ) : ℤ) ^ (d - 1 - t) =
          ∑ t ∈ Finset.range d, ((3 ^ o' : ℕ) : ℤ) ^ (d - 1 - t) * ((2 ^ k' : ℕ) : ℤ) ^ t :=
        Finset.sum_congr rfl (fun t _ => mul_comm _ _)
      rw [hcomm, mul_comm] at hgs
      rw [Nat.cast_sub (le_of_lt hpk'), Nat.cast_sub (le_of_lt hpk)]
      push_cast at hgs ⊢
      rw [hgs, ← pow_mul, ← pow_mul, mul_comm k' d, mul_comm o' d, ← ho_eq, ← hk_eq]
    exact_mod_cast hZ
  -- Now deduce (2^k' - 3^o') * x 0 = christoffelB0 2 3 o' k'
  have hres' : (2 ^ k' - 3 ^ o') * x ⟨0, ho1⟩ = christoffelB0 2 3 o' k' := by
    have hmul : (2 ^ k - 3 ^ o) * ((2 ^ k' - 3 ^ o') * x ⟨0, ho1⟩) =
        (2 ^ k - 3 ^ o) * christoffelB0 2 3 o' k' := by
      calc (2 ^ k - 3 ^ o) * ((2 ^ k' - 3 ^ o') * x ⟨0, ho1⟩)
          = (2 ^ k' - 3 ^ o') * ((2 ^ k - 3 ^ o) * x ⟨0, ho1⟩) := by ring
        _ = (2 ^ k' - 3 ^ o') * christoffelB0 2 3 o k := by rw [hres]
        _ = (2 ^ k - 3 ^ o) * christoffelB0 2 3 o' k' := hB_scale
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hpk) hmul
  have hdvd' : (2 ^ k' - 3 ^ o') ∣ christoffelB0 2 3 o' k' := ⟨x ⟨0, ho1⟩, hres'.symm⟩
  have hrig' := collatz_christoffel_universal_gcd_rigidity 2 3 o' k' le_rfl (by omega) (by decide) ho'_pos hk'_pos hcop' hpk'
  rw [Nat.gcd_eq_left hdvd'] at hrig'
  have hD1' : 2 ^ k' - 3 ^ o' = 1 := Nat.dvd_one.mp hrig'
  have h2k'_eq : 2 ^ k' = 3 ^ o' + 1 := by omega
  -- If o' ≥ 2, mod 8 gives contradiction!
  have ho'1 : o' = 1 := by
    by_contra hne
    have ho'2 : 2 ≤ o' := by omega
    have h3_ge9 : 9 ≤ 3 ^ o' := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ o' := Nat.pow_le_pow_right (by omega) ho'2
    have hk'4 : 4 ≤ k' := by
      by_contra hlt
      have : 2 ^ k' ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h8 : 8 ∣ 3 ^ o' + 1 := by
      rw [← h2k'_eq]; simpa using (Nat.pow_dvd_pow 2 (by omega : 3 ≤ k'))
    have hmod8 : 3 ^ o' % 8 = 1 ∨ 3 ^ o' % 8 = 3 := by
      induction o' with
      | zero => left; norm_num
      | succ n ih =>
        rw [pow_succ, Nat.mul_mod]
        rcases ih with h | h <;> rw [h] <;> omega
    have h0 : (3 ^ o' + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
    omega
  have hk'2 : k' = 2 := by
    rw [ho'1, pow_one] at h2k'_eq
    have : 2 ^ k' = 2 ^ 2 := by omega
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) this
  have hk2o : k = 2 * o := by rw [hk_eq, ho_eq, ho'1, hk'2]; ring
  refine ⟨hk2o, ?_⟩
  -- With k = 2 * o, balancedWord o (2 * o) i = 2 for all i, so 4 * x (π i) = 3 * x i + 1 ⟹ x i = 1!
  have hbw2 : ∀ i : Fin o, (balancedWord o (k : ℤ) i).toNat = 2 := by
    intro i; unfold balancedWord
    rw [hk2o]
    have h1 : (((i.val : ℤ) + 1) * ((2 * o : ℕ) : ℤ)) / (o : ℤ) = 2 * ((i.val : ℤ) + 1) := by
      push_cast
      rw [show ((i.val : ℤ) + 1) * (2 * (o : ℤ)) = (2 * ((i.val : ℤ) + 1)) * (o : ℤ) by ring,
          Int.mul_ediv_cancel _ (by omega)]
    have h2 : ((i.val : ℤ) * ((2 * o : ℕ) : ℤ)) / (o : ℤ) = 2 * (i.val : ℤ) := by
      push_cast
      rw [show (i.val : ℤ) * (2 * (o : ℤ)) = (2 * (i.val : ℤ)) * (o : ℤ) by ring,
          Int.mul_ediv_cancel _ (by omega)]
    rw [h1, h2]; omega
  have h4x : ∀ i : Fin o, 4 * x (cycPerm o i) = 3 * x i + 1 := by
    intro i; have h := hcyc i; rw [hbw2 i] at h; norm_num at h; exact h
  have hsum4 : 4 * ∑ i : Fin o, x i = 3 * ∑ i : Fin o, x i + o := by
    have h1 : ∑ i : Fin o, 4 * x (cycPerm o i) = ∑ i : Fin o, (3 * x i + 1) :=
      Finset.sum_congr rfl (fun i _ => h4x i)
    rw [← Finset.mul_sum, Equiv.sum_comp (cycPerm o) x, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at h1
    exact h1
  have hsum_eq : ∑ i : Fin o, x i = o := by omega
  intro i
  by_contra hne
  have hge2 : 2 ≤ x i := by have := hx1 i; omega
  have hsum_gt : o < ∑ j : Fin o, x j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : o - 1 ≤ ∑ j ∈ Finset.univ.erase i, x j := by
      calc o - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, smul_eq_mul, mul_one]
        _ ≤ ∑ j ∈ Finset.univ.erase i, x j := Finset.sum_le_sum (fun j _ => hx1 j)
    omega
  omega

/-! ### Round 10: Universal Companion-Matrix Defect-Determinant Divisibility, Signed Classification & 1-Swap Hadamard Bounds -/

/-- Companion matrix `C(o, p) ∈ M_o(ℤ)` of `X^o - p` satisfying `C *ᵥ (1, t, …, t^{o-1}) = t • (1, t, …, t^{o-1})`

whenever `t^o = p`. -/
def companionRad (o : ℕ) (p : ℤ) : Matrix (Fin o) (Fin o) ℤ :=
  fun i j => if i.val + 1 = j.val then 1 else if i.val + 1 = o ∧ j.val = 0 then p else 0

/-- Helper: `companionRad o p` mapped to any commutative ring `R` has `(1, t, …, t^{o-1})` as an eigenvector
with eigenvalue `t` whenever `t^o = (p : R)`. -/
private lemma companionRad_mulVec_vandermonde
    {o : ℕ} (ho : 1 ≤ o) {R : Type*} [CommRing R] (p : ℤ) (t : R) (ht : t ^ o = (p : R)) :
    Matrix.mulVec ((companionRad o p).map (Int.cast : ℤ → R)) (fun j : Fin o => t ^ j.val) =
      t • (fun j : Fin o => t ^ j.val) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val + 1 < o
  · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin o)]
    · simp only [companionRad, ↓reduceIte, Int.cast_one, one_mul, pow_succ']
    · intro j _ hj
      have hne1 : ¬ (i.val + 1 = j.val) := fun h => hj (Fin.ext h.symm)
      have hne2 : ¬ (i.val + 1 = o ∧ j.val = 0) := fun h => by omega
      simp only [companionRad, hne1, hne2, ↓reduceIte, Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hieq : i.val + 1 = o := by omega
    rw [Finset.sum_eq_single (⟨0, ho⟩ : Fin o)]
    · simp only [companionRad, hieq, show ¬ (o = 0) by omega, and_self, ↓reduceIte, pow_zero, mul_one]
      rw [← pow_succ', hieq, ht]
    · intro j _ hj
      have hne1 : ¬ (i.val + 1 = j.val) := by omega
      have hne2 : ¬ (i.val + 1 = o ∧ j.val = 0) := fun h => hj (Fin.ext h.2)
      simp only [companionRad, hne1, hne2, ↓reduceIte, Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: powers of `companionRad o p` act on the Vandermonde vector by `t^m`. -/
private lemma companionRad_pow_mulVec_vandermonde
    {o : ℕ} (ho : 1 ≤ o) {R : Type*} [CommRing R] (p : ℤ) (t : R) (ht : t ^ o = (p : R)) (m : ℕ) :
    Matrix.mulVec (((companionRad o p).map (Int.cast : ℤ → R)) ^ m) (fun j : Fin o => t ^ j.val) =
      (t ^ m) • (fun j : Fin o => t ^ j.val) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        companionRad_mulVec_vandermonde ho p t ht, smul_smul, ← pow_succ]

/-- **Universal Companion-Matrix Defect-Determinant Divisibility (Arbitrary Defect Words `δ : Fin o → ℕ`):** -/
theorem collatz_companion_defect_det_dvd
    {o : ℕ} (ho : 1 ≤ o) (p q k : ℕ) (_hp : 2 ≤ p) (_hq : 1 ≤ q) (hcop_pq : Nat.Coprime p q)
    (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k) (hpk : q ^ o < p ^ k)
    (δ : Fin o → ℕ) :
    (Nat.gcd (p ^ k - q ^ o)
        (∑ r : Fin o, q ^ (o - 1 - r.val) * p ^ ((r.val * k) / o + δ r)) : ℤ) ∣
      (((p : ℤ) - 1) • (1 : Matrix (Fin o) (Fin o) ℤ) +
        (companionRad o (p : ℤ) - 1) *
          ∑ r : Fin o, ((p : ℤ) ^ (δ r) - 1) • (companionRad o (p : ℤ)) ^ (o - 1 - (r.val * k) % o)).det := by
  set B : ℕ := ∑ r : Fin o, q ^ (o - 1 - r.val) * p ^ ((r.val * k) / o + δ r)
  set D : ℕ := p ^ k - q ^ o
  set M : ℕ := Nat.gcd D B
  set A : Matrix (Fin o) (Fin o) ℤ :=
    ((p : ℤ) - 1) • (1 : Matrix (Fin o) (Fin o) ℤ) +
      (companionRad o (p : ℤ) - 1) *
        ∑ r : Fin o, ((p : ℤ) ^ (δ r) - 1) • (companionRad o (p : ℤ)) ^ (o - 1 - (r.val * k) % o)
  have hM_D : M ∣ D := Nat.gcd_dvd_left D B
  have hM_B : M ∣ B := Nat.gcd_dvd_right D B
  by_cases hM0 : M = 0
  · exfalso
    have hD_pos : 0 < D := Nat.sub_pos_of_lt hpk
    exact (Nat.pos_iff_ne_zero.mp (Nat.gcd_pos_of_pos_left B hD_pos)) hM0
  have : NeZero M := ⟨hM0⟩
  -- Prove (A.det : ZMod M) = 0, then apply ZMod.intCast_zmod_eq_zero_iff_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- Coprimality of p and q with M
  have hcop_p_M : Nat.Coprime p M := by
    apply Nat.Coprime.coprime_dvd_right hM_D
    apply Nat.coprime_of_dvd'
    intro r hr hrp hrD
    have hrpk : r ∣ p ^ k := dvd_pow hrp (by omega)
    have hrqo : r ∣ q ^ o := by
      have hadd : D + q ^ o = p ^ k := Nat.sub_add_cancel (le_of_lt hpk)
      exact (Nat.dvd_add_right hrD).mp (hadd ▸ hrpk)
    have hrq : r ∣ q := hr.dvd_of_dvd_pow hrqo
    have h1 := Nat.dvd_gcd hrp hrq
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop_pq] at h1; exact h1
  have hcop_q_M : Nat.Coprime q M := by
    apply Nat.Coprime.coprime_dvd_right hM_D
    apply Nat.coprime_of_dvd'
    intro r hr hrq hrD
    have hrqo : r ∣ q ^ o := dvd_pow hrq (by omega)
    have hrpk : r ∣ p ^ k := by
      have hadd : D + q ^ o = p ^ k := Nat.sub_add_cancel (le_of_lt hpk)
      exact hadd ▸ dvd_add hrD hrqo
    have hrp : r ∣ p := hr.dvd_of_dvd_pow hrpk
    have h1 := Nat.dvd_gcd hrp hrq
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop_pq] at h1; exact h1
  -- Units p_u, q_u in (ZMod M)ˣ satisfying p_u^k = q_u^o
  let pu : (ZMod M)ˣ := ZMod.unitOfCoprime p hcop_p_M
  let qu : (ZMod M)ˣ := ZMod.unitOfCoprime q hcop_q_M
  have hpu_val : (pu : ZMod M) = (p : ZMod M) := ZMod.coe_unitOfCoprime p hcop_p_M
  have hqu_val : (qu : ZMod M) = (q : ZMod M) := ZMod.coe_unitOfCoprime q hcop_q_M
  have hpk_eq_qo : pu ^ k = qu ^ o := by
    apply Units.ext
    push_cast
    rw [hpu_val, hqu_val]
    have hD0 : ((D : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff D M).mpr hM_D
    have hadd : ((D + q ^ o : ℕ) : ZMod M) = ((p ^ k : ℕ) : ZMod M) := by
      rw [Nat.sub_add_cancel (le_of_lt hpk)]
    push_cast at hadd
    rw [hD0, zero_add] at hadd
    exact hadd.symm
  -- Bézout unit t = pu^u * qu^v with t^o = pu and t^k = qu
  have hbez := Int.gcd_eq_gcd_ab (o : ℤ) (k : ℤ)
  have hgcd1 : Int.gcd (o : ℤ) (k : ℤ) = 1 := by exact_mod_cast Nat.coprime_iff_gcd_eq_one.mp hcop_ok
  rw [hgcd1] at hbez
  let u : ℤ := Int.gcdA (o : ℤ) (k : ℤ)
  let v_bez : ℤ := Int.gcdB (o : ℤ) (k : ℤ)
  have huv : u * (o : ℤ) + v_bez * (k : ℤ) = 1 := by push_cast at hbez; linarith
  let tu : (ZMod M)ˣ := pu ^ u * qu ^ v_bez
  have hpk_z : pu ^ (k : ℤ) = qu ^ (o : ℤ) := by exact_mod_cast hpk_eq_qo
  have htu_o : tu ^ o = pu := by
    have h1 : tu ^ (o : ℤ) = pu := by
      dsimp only [tu]
      calc (pu ^ u * qu ^ v_bez) ^ (o : ℤ)
          = (pu ^ u) ^ (o : ℤ) * (qu ^ v_bez) ^ (o : ℤ) := mul_zpow _ _ _
        _ = pu ^ (u * (o : ℤ)) * qu ^ (v_bez * (o : ℤ)) := by rw [← zpow_mul, ← zpow_mul]
        _ = pu ^ (u * (o : ℤ)) * (qu ^ (o : ℤ)) ^ v_bez := by congr 1; rw [mul_comm v_bez (o : ℤ), zpow_mul]
        _ = pu ^ (u * (o : ℤ)) * (pu ^ (k : ℤ)) ^ v_bez := by rw [← hpk_z]
        _ = pu ^ (u * (o : ℤ) + (k : ℤ) * v_bez) := by rw [← zpow_mul, ← zpow_add]
        _ = pu ^ (1 : ℤ) := by rw [show u * (o : ℤ) + (k : ℤ) * v_bez = 1 by linarith]
        _ = pu := zpow_one pu
    exact_mod_cast h1
  have htu_k : tu ^ k = qu := by
    have h1 : tu ^ (k : ℤ) = qu := by
      dsimp only [tu]
      calc (pu ^ u * qu ^ v_bez) ^ (k : ℤ)
          = (pu ^ u) ^ (k : ℤ) * (qu ^ v_bez) ^ (k : ℤ) := mul_zpow _ _ _
        _ = pu ^ (u * (k : ℤ)) * qu ^ (v_bez * (k : ℤ)) := by rw [← zpow_mul, ← zpow_mul]
        _ = (pu ^ (k : ℤ)) ^ u * qu ^ (v_bez * (k : ℤ)) := by congr 1; rw [mul_comm u (k : ℤ), zpow_mul]
        _ = (qu ^ (o : ℤ)) ^ u * qu ^ (v_bez * (k : ℤ)) := by rw [hpk_z]
        _ = qu ^ ((o : ℤ) * u + v_bez * (k : ℤ)) := by rw [← zpow_mul, ← zpow_add]
        _ = qu ^ (1 : ℤ) := by rw [show (o : ℤ) * u + v_bez * (k : ℤ) = 1 by linarith]
        _ = qu := zpow_one qu
    exact_mod_cast h1
  let t : ZMod M := (tu : ZMod M)
  have ht_o : t ^ o = ((p : ℤ) : ZMod M) := by
    have : (tu ^ o : (ZMod M)ˣ) = pu := htu_o
    have h2 := congr_arg Units.val this
    push_cast at h2 ⊢
    rw [h2, hpu_val]
  have ht_k : t ^ k = (q : ZMod M) := by
    have : (tu ^ k : (ZMod M)ˣ) = qu := htu_k
    have h2 := congr_arg Units.val this
    push_cast at h2 ⊢
    rw [h2, hqu_val]
  -- Evaluate the defect polynomial at t: it equals (t - 1) * t^{-(o-1)(k-1)} * (B : ZMod M) = 0!
  have hB0_mod : (B : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff B M).mpr hM_B
  have hpoly_zero : (((p : ℤ) - 1 : ℤ) : ZMod M) +
      (t - 1) * ∑ r : Fin o, (((p : ℤ) ^ (δ r) - 1 : ℤ) : ZMod M) * t ^ (o - 1 - (r.val * k) % o) = 0 := by
    -- Bijection r ↦ o - 1 - (r * k) % o on Fin o gives ∑ t^(o - 1 - (r*k)%o) = ∑ t^j
    have hbij : Function.Bijective (fun r : Fin o => (⟨o - 1 - (r.val * k) % o, by omega⟩ : Fin o)) := by
      apply Finite.injective_iff_bijective.mp
      intro r₁ r₂ h
      have hv : o - 1 - (r₁.val * k) % o = o - 1 - (r₂.val * k) % o := congr_arg Fin.val h
      have hlt1 : (r₁.val * k) % o < o := Nat.mod_lt _ (by omega)
      have hlt2 : (r₂.val * k) % o < o := Nat.mod_lt _ (by omega)
      have hmod : (r₁.val * k) % o = (r₂.val * k) % o := by omega
      have hmeq : r₁.val * k ≡ r₂.val * k [MOD o] := hmod
      have hcancel : r₁.val ≡ r₂.val [MOD o] := Nat.ModEq.cancel_right_of_coprime hcop_ok hmeq
      exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hcancel; exact hcancel)
    let e : Fin o ≃ Fin o := Equiv.ofBijective _ hbij
    have hgeom : (t - 1) * ∑ r : Fin o, t ^ (o - 1 - (r.val * k) % o) = (((p : ℤ) - 1 : ℤ) : ZMod M) := by
      have hsum_e : ∑ r : Fin o, t ^ (o - 1 - (r.val * k) % o) = ∑ j : Fin o, t ^ j.val := by
        have := Equiv.sum_comp e (fun j : Fin o => t ^ j.val)
        simpa [e] using this
      rw [hsum_e, Fin.sum_univ_eq_sum_range (fun j => t ^ j) o, mul_comm, geom_sum_mul, ht_o]
      push_cast; rfl
    have hcomb : (((p : ℤ) - 1 : ℤ) : ZMod M) +
        (t - 1) * ∑ r : Fin o, (((p : ℤ) ^ (δ r) - 1 : ℤ) : ZMod M) * t ^ (o - 1 - (r.val * k) % o) =
        (t - 1) * ∑ r : Fin o, (((p : ℤ) : ZMod M) ^ (δ r)) * t ^ (o - 1 - (r.val * k) % o) := by
      rw [← hgeom, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro r _
      push_cast; ring
    rw [hcomb]
    -- Multiply by t^((o - 1) * (k - 1)) which is a unit (tu ^ ((o - 1) * (k - 1)))
    have ht_o_nat : t ^ o = (p : ZMod M) := by simpa using ht_o
    have hsum_B : t ^ ((o - 1) * (k - 1)) * ∑ r : Fin o, (((p : ℤ) : ZMod M) ^ (δ r)) * t ^ (o - 1 - (r.val * k) % o) = (B : ZMod M) := by
      rw [Finset.mul_sum]
      dsimp only [B]; push_cast
      apply Finset.sum_congr rfl; intro r _
      rw [← ht_o_nat, ← ht_k]
      have hexp : (o - 1) * (k - 1) + (o - 1 - (r.val * k) % o) + o * (δ r) =
          k * (o - 1 - r.val) + o * ((r.val * k) / o + δ r) := by
        have hdm : o * ((r.val * k) / o) + (r.val * k) % o = r.val * k := Nat.div_add_mod (r.val * k) o
        have h1 : (o - 1) * (k - 1) + (o - 1) = (o - 1) * k := by
          have : (o - 1) * (k - 1) + (o - 1) * 1 = (o - 1) * ((k - 1) + 1) := (mul_add _ _ _).symm
          rw [mul_one, show k - 1 + 1 = k by omega] at this; exact this
        have h2 : (r.val * k) % o ≤ o - 1 := by have := Nat.mod_lt (r.val * k) (by omega : 0 < o); omega
        have h2' : (o - 1 - (r.val * k) % o) + (r.val * k) % o = o - 1 := Nat.sub_add_cancel h2
        have h3 : r.val ≤ o - 1 := by omega
        have h4 : k * (o - 1 - r.val) + r.val * k = (o - 1) * k := by
          rw [mul_comm k (o - 1 - r.val), ← add_mul, Nat.sub_add_cancel h3]
        nlinarith
      calc t ^ ((o - 1) * (k - 1)) * ((t ^ o) ^ (δ r) * t ^ (o - 1 - (r.val * k) % o))
          = t ^ ((o - 1) * (k - 1) + (o - 1 - (r.val * k) % o) + o * (δ r)) := by
              rw [← pow_mul, pow_add, pow_add]; ring
        _ = t ^ (k * (o - 1 - r.val) + o * ((r.val * k) / o + δ r)) := by rw [hexp]
        _ = (t ^ k) ^ (o - 1 - r.val) * (t ^ o) ^ ((r.val * k) / o + δ r) := by
              rw [pow_add, pow_mul, pow_mul]
    have hunit : IsUnit (t ^ ((o - 1) * (k - 1))) := (tu ^ ((o - 1) * (k - 1))).isUnit
    have hsum0 : ∑ r : Fin o, (((p : ℤ) : ZMod M) ^ (δ r)) * t ^ (o - 1 - (r.val * k) % o) = 0 := by
      rw [hB0_mod] at hsum_B
      exact hunit.mul_right_eq_zero.mp hsum_B
    rw [hsum0, mul_zero]
  -- 4-line companion-matrix adjugate argument in ZMod M
  let v : Fin o → ZMod M := fun j => t ^ j.val
  let Am : Matrix (Fin o) (Fin o) (ZMod M) := A.map (Int.cast : ℤ → ZMod M)
  have hAm_v : Matrix.mulVec Am v = 0 := by
    have hmap : Am = (((p : ℤ) - 1 : ℤ) : ZMod M) • (1 : Matrix (Fin o) (Fin o) (ZMod M)) +
        ((companionRad o (p : ℤ)).map (Int.cast : ℤ → ZMod M) - 1) *
          ∑ r : Fin o, (((p : ℤ) ^ (δ r) - 1 : ℤ) : ZMod M) •
            ((companionRad o (p : ℤ)).map (Int.cast : ℤ → ZMod M)) ^ (o - 1 - (r.val * k) % o) := by
      let f : ℤ →+* ZMod M := Int.castRingHom (ZMod M)
      change f.mapMatrix A = _
      dsimp only [A]
      rw [map_add, map_mul, map_sub, map_one, map_sum]
      congr 1
      · ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, f]
        split_ifs <;> simp
      · congr 1
        apply Finset.sum_congr rfl; intro r _
        have hsmul : (((p : ℤ) ^ (δ r) - 1) • (companionRad o (p : ℤ)) ^ (o - 1 - (r.val * k) % o)).map f =
            (((p : ℤ) ^ (δ r) - 1 : ℤ) : ZMod M) • ((companionRad o (p : ℤ)) ^ (o - 1 - (r.val * k) % o)).map f := by
          ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, f, map_mul]; rfl
        rw [RingHom.mapMatrix_apply, hsmul]
        congr 1
        exact map_pow f.mapMatrix (companionRad o (p : ℤ)) (o - 1 - (r.val * k) % o)
    rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.sum_mulVec]
    have hsum_v : ∑ r : Fin o, Matrix.mulVec
        ((((p : ℤ) ^ (δ r) - 1 : ℤ) : ZMod M) • ((companionRad o (p : ℤ)).map (Int.cast : ℤ → ZMod M)) ^ (o - 1 - (r.val * k) % o)) v =
        (∑ r : Fin o, (((p : ℤ) ^ (δ r) - 1 : ℤ) : ZMod M) * t ^ (o - 1 - (r.val * k) % o)) • v := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl; intro r _
      rw [Matrix.smul_mulVec, companionRad_pow_mulVec_vandermonde ho (p : ℤ) t ht_o, smul_smul]
    rw [hsum_v, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
        companionRad_mulVec_vandermonde ho (p : ℤ) t ht_o]
    have hsub_v : t • v - v = (t - 1) • v := by rw [sub_smul, one_smul]
    rw [hsub_v, smul_smul, ← add_smul, mul_comm _ (t - 1), hpoly_zero, zero_smul]
  have hadj : Matrix.mulVec (Am.adjugate * Am) v = 0 := by
    rw [← Matrix.mulVec_mulVec, hAm_v, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have h0 := congr_fun hadj ⟨0, ho⟩
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, pow_zero, mul_one] at h0
  have hdet_map : (A.det : ZMod M) = Am.det := by
    dsimp only [Am]
    exact RingHom.map_det (Int.castRingHom (ZMod M)) A
  rw [hdet_map]; exact h0


/-- **Complete Classification of ALL Positive and Negative Primitive Integer Christoffel `3x + 1` Cycles:** -/
theorem collatz_complete_signed_christoffel_3x1_classification
    (o k : ℕ) (ho : 1 ≤ o) (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k) :
    Int.natAbs ((2 : ℤ) ^ k - (3 : ℤ) ^ o) ∣ christoffelB0 2 3 o k ↔
      (o = 1 ∧ k = 2) ∨ (o = 1 ∧ k = 1) ∨ (o = 2 ∧ k = 3) := by
  constructor
  · intro hdvd
    -- First show Int.natAbs (2^k - 3^o) ∣ 1 via Stern-Brocot determinant identity!
    have hex_farey : ∃ o₂ k₂ : ℕ, 1 ≤ o₂ ∧ k₂ * o = k * o₂ + 1 := by
      by_cases ho1 : o = 1
      · exact ⟨1, k + 1, le_rfl, by rw [ho1]; ring⟩
      · have hbez := Int.gcd_eq_gcd_ab (o : ℤ) (k : ℤ)
        have hgcd1 : Int.gcd (o : ℤ) (k : ℤ) = 1 := by exact_mod_cast Nat.coprime_iff_gcd_eq_one.mp hcop_ok
        rw [hgcd1] at hbez
        set o₂_z : ℤ := (-Int.gcdB (o : ℤ) (k : ℤ)) % (o : ℤ)
        have ho_z_pos : (0 : ℤ) < (o : ℤ) := by omega
        have ho₂_nn : 0 ≤ o₂_z := Int.emod_nonneg _ (ne_of_gt ho_z_pos)
        have hdvd_z : (o : ℤ) ∣ ((k : ℤ) * o₂_z + 1) := by
          have hmod : o₂_z ≡ -Int.gcdB (o : ℤ) (k : ℤ) [ZMOD (o : ℤ)] := Int.mod_modEq _ _
          have h1 : (k : ℤ) * o₂_z + 1 ≡ (k : ℤ) * (-Int.gcdB (o : ℤ) (k : ℤ)) + 1 [ZMOD (o : ℤ)] :=
            (hmod.mul_left (k : ℤ)).add_right 1
          have h2 : (k : ℤ) * (-Int.gcdB (o : ℤ) (k : ℤ)) + 1 = (o : ℤ) * Int.gcdA (o : ℤ) (k : ℤ) := by
            push_cast at hbez; linarith
          rw [h2] at h1
          exact Int.modEq_zero_iff_dvd.mp (h1.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
        have ho₂_pos : 1 ≤ o₂_z.toNat := by
          by_contra h0
          have hz : o₂_z = 0 := by omega
          rw [hz, mul_zero, zero_add] at hdvd_z
          have h1 : o ∣ 1 := by exact_mod_cast hdvd_z
          have := Nat.dvd_one.mp h1; omega
        obtain ⟨k₂_z, hk₂_eq⟩ := hdvd_z
        have hk₂_nn : 0 ≤ k₂_z := by nlinarith
        refine ⟨o₂_z.toNat, k₂_z.toNat, ho₂_pos, ?_⟩
        have : ((k₂_z.toNat : ℤ) * (o : ℤ)) = (k : ℤ) * (o₂_z.toNat : ℤ) + 1 := by
          rw [Int.toNat_of_nonneg hk₂_nn, Int.toNat_of_nonneg ho₂_nn]; linarith
        exact_mod_cast this
    obtain ⟨o₂, k₂, ho₂, hfarey⟩ := hex_farey
    obtain ⟨_, a, b, hdet⟩ := collatz_christoffel_stern_brocot_determinant 2 3 o k o₂ k₂ (by omega) ho ho₂ hfarey
    set M : ℕ := Int.natAbs ((2 : ℤ) ^ k - (3 : ℤ) ^ o)
    have hM_dvd_D : (M : ℤ) ∣ ((2 : ℤ) ^ k - (3 : ℤ) ^ o) := Int.natAbs_dvd.mpr dvd_rfl
    have hM_dvd_B : (M : ℤ) ∣ (christoffelB0 2 3 o k : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have hM_dvd_rhs : (M : ℤ) ∣ (2 : ℤ) ^ a * (3 : ℤ) ^ b := by
      have hdet' : (christoffelB0 2 3 o k : ℤ) * ((2 : ℤ) ^ k₂ - (3 : ℤ) ^ o₂) -
          (christoffelB0 2 3 o₂ k₂ : ℤ) * ((2 : ℤ) ^ k - (3 : ℤ) ^ o) =
          ((2 : ℤ) - 1) * (2 : ℤ) ^ a * (3 : ℤ) ^ b := by simpa only [Nat.cast_ofNat] using hdet
      have h1 : (M : ℤ) ∣ ((2 : ℤ) - 1) * (2 : ℤ) ^ a * (3 : ℤ) ^ b := by
        rw [← hdet']
        exact dvd_sub (dvd_mul_of_dvd_left hM_dvd_B _) (dvd_mul_of_dvd_right hM_dvd_D _)
      simpa using h1
    have hM_dvd_nat : M ∣ 2 ^ a * 3 ^ b := by
      have hcast : ((2 ^ a * 3 ^ b : ℕ) : ℤ) = (2 : ℤ) ^ a * (3 : ℤ) ^ b := by push_cast; rfl
      rw [← hcast] at hM_dvd_rhs; exact Int.natCast_dvd_natCast.mp hM_dvd_rhs
    have hcop_2 : Nat.Coprime 2 M := by
      apply Nat.coprime_of_dvd'
      intro r hr hr2 hrM
      have hr2_eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
      subst hr2_eq
      have h2_D : (2 : ℤ) ∣ ((2 : ℤ) ^ k - (3 : ℤ) ^ o) := dvd_trans (Int.natCast_dvd_natCast.mpr hrM) hM_dvd_D
      have h2_2k : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self (2 : ℤ) (by omega)
      have h2_3o : (2 : ℤ) ∣ (3 : ℤ) ^ o := (dvd_sub_right h2_2k).mp h2_D
      have h2_3 : (2 : ℕ) ∣ 3 ^ o := by exact_mod_cast h2_3o
      have : (2 : ℕ) ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2_3
      omega
    have hcop_3 : Nat.Coprime 3 M := by
      apply Nat.coprime_of_dvd'
      intro r hr hr3 hrM
      have hr3_eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hr3
      subst hr3_eq
      have h3_D : (3 : ℤ) ∣ ((2 : ℤ) ^ k - (3 : ℤ) ^ o) := dvd_trans (Int.natCast_dvd_natCast.mpr hrM) hM_dvd_D
      have h3_3o : (3 : ℤ) ∣ (3 : ℤ) ^ o := dvd_pow_self (3 : ℤ) (by omega)
      have h3_2k : (3 : ℤ) ∣ (2 : ℤ) ^ k := (dvd_sub_left h3_3o).mp h3_D
      have h3_2 : (3 : ℕ) ∣ 2 ^ k := by exact_mod_cast h3_2k
      have : (3 : ℕ) ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_2
      omega
    have hM1 : M = 1 := by
      have h1 : M ∣ 2 ^ a := (hcop_3.symm.pow_right b).dvd_of_dvd_mul_right hM_dvd_nat
      have h2 : M ∣ 1 := (hcop_2.symm.pow_right a).dvd_of_dvd_mul_right (by simpa using h1)
      exact Nat.dvd_one.mp h2
    -- Now |2^k - 3^o| = 1, so either 2^k = 3^o + 1 or 3^o = 2^k + 1
    have hcases : 2 ^ k = 3 ^ o + 1 ∨ 3 ^ o = 2 ^ k + 1 := by
      have h1 : (2 : ℤ) ^ k - (3 : ℤ) ^ o = 1 ∨ (2 : ℤ) ^ k - (3 : ℤ) ^ o = -1 := by
        have := Int.natAbs_eq ((2 : ℤ) ^ k - (3 : ℤ) ^ o); omega
      rcases h1 with h1 | h1
      · left; exact_mod_cast (by push_cast; linarith : ((2 ^ k : ℕ) : ℤ) = ((3 ^ o + 1 : ℕ) : ℤ))
      · right; exact_mod_cast (by push_cast; linarith : ((3 ^ o : ℕ) : ℤ) = ((2 ^ k + 1 : ℕ) : ℤ))
    rcases hcases with hpos | hneg
    · -- Case 2^k = 3^o + 1 ⟹ (o, k) = (1, 2)
      left
      by_cases ho1 : o = 1
      · refine ⟨ho1, ?_⟩
        rw [ho1, pow_one] at hpos
        have : 2 ^ k = 2 ^ 2 := by omega
        exact Nat.pow_right_injective (by omega : 2 ≤ 2) this
      · exfalso
        have h3_ge9 : 9 ≤ 3 ^ o := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ o := Nat.pow_le_pow_right (by omega) (by omega)
        have hk4 : 4 ≤ k := by
          by_contra hlt; have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega); omega
        have h8 : 8 ∣ 3 ^ o + 1 := by rw [← hpos]; simpa using (Nat.pow_dvd_pow 2 (by omega : 3 ≤ k))
        have hmod8 : ∀ n : ℕ, 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
          intro n; induction n with
          | zero => left; norm_num
          | succ m ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> omega
        have hmod8o := hmod8 o
        have h0 : (3 ^ o + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
        omega
    · -- Case 3^o = 2^k + 1 ⟹ (o, k) = (1, 1) or (2, 3)
      right
      by_cases ho1 : o = 1
      · left; refine ⟨ho1, ?_⟩
        rw [ho1, pow_one] at hneg
        have : 2 ^ k = 2 ^ 1 := by omega
        exact Nat.pow_right_injective (by omega : 2 ≤ 2) this
      · right
        -- If o is odd (≥ 3): 3^o ≡ 3 (mod 4) ⟹ 2^k = 3^o - 1 ≡ 2 (mod 4) ⟹ k = 1 ⟹ 3^o = 3 ⟹ o = 1, contradiction!
        have hoev : o % 2 = 0 := by
          by_contra hodd
          have h3_mod4 : 3 ^ o % 4 = 3 := by
            obtain ⟨m, hm⟩ : ∃ m, o = 2 * m + 1 := ⟨o / 2, by omega⟩
            rw [hm, pow_succ, pow_mul]
            have h9 : ∀ n, (3 ^ 2) ^ n % 4 = 1 := by
              intro n; induction n with
              | zero => norm_num
              | succ u ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
            rw [Nat.mul_mod, h9 m]
          have h2k_mod4 : 2 ^ k % 4 = 2 := by omega
          have hk1' : k = 1 := by
            by_contra hne
            have h4 : 4 ∣ 2 ^ k := by simpa using (Nat.pow_dvd_pow 2 (by omega : 2 ≤ k))
            have : 2 ^ k % 4 = 0 := Nat.mod_eq_zero_of_dvd h4; omega
          rw [hk1', pow_one] at hneg
          have h3_ge9 : 9 ≤ 3 ^ o := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ o := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        -- Even o = 2m (m ≥ 1): 2^k = (3^m - 1)(3^m + 1), two powers of 2 differing by 2 ⟹ 3^m - 1 = 2 ⟹ m = 1!
        obtain ⟨m, hm⟩ : ∃ m, o = 2 * m := ⟨o / 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ k := by
          have h3m_ge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
          have hZ : (((3 ^ m - 1) * (3 ^ m + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub h3m_ge1, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
            have h3o : ((3 ^ o : ℕ) : ℤ) = ((3 ^ m : ℕ) : ℤ) * ((3 ^ m : ℕ) : ℤ) := by
              rw [hm, two_mul, pow_add]; push_cast; rfl
            have hnegZ : ((3 ^ o : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) + 1 := by exact_mod_cast hneg
            push_cast at h3o hnegZ ⊢; linarith
          exact_mod_cast hZ
        -- (3^m - 1) and (3^m + 1) both divide 2^k, and gcd(3^m - 1, 3^m + 1) = 2, so 3^m - 1 ≤ 2 or 4 ∣ both (impossible!)
        have hm_eq1 : m = 1 := by
          by_contra hm_ne1
          have hm2 : 2 ≤ m := by omega
          have h3m_ge9 : 9 ≤ 3 ^ m := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm2
          -- Both 3^m - 1 and 3^m + 1 are powers of 2 ≥ 8, so both are divisible by 4, contradicting (3^m+1)-(3^m-1)=2!
          obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ m + 1, hfac.symm⟩
          obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ m - 1, by rw [mul_comm, hfac]⟩
          have ha2 : 2 ≤ a := by
            by_contra hlt; have : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega); omega
          have hb2 : 2 ≤ b := by
            by_contra hlt; have : 2 ^ b ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega); omega
          have h4a : 4 ∣ 3 ^ m - 1 := by rw [ha]; simpa using (Nat.pow_dvd_pow 2 ha2)
          have h4b : 4 ∣ 3 ^ m + 1 := by rw [hb]; simpa using (Nat.pow_dvd_pow 2 hb2)
          have h4_2 : 4 ∣ 2 := by
            have : (3 ^ m - 1) + 2 = 3 ^ m + 1 := by omega
            exact (Nat.dvd_add_right h4a).mp (this ▸ h4b)
          omega
        have ho2 : o = 2 := by omega
        refine ⟨ho2, ?_⟩
        rw [ho2] at hneg
        have : 2 ^ k = 2 ^ 3 := by norm_num at hneg; omega
        exact Nat.pow_right_injective (by omega : 2 ≤ 2) this
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Exact entry formula for powers `(companionRad o p)^m` when `m < o`:
`((companionRad o p)^m) i l = 1` if `i + m = l`, `p` if `i + m = l + o`, else `0`. -/
private lemma companionRad_pow_apply
    {o : ℕ} (ho : 1 ≤ o) (p : ℤ) (m : ℕ) (hm : m < o) (i l : Fin o) :
    ((companionRad o p) ^ m) i l =
      if i.val + m = l.val then 1 else if i.val + m = l.val + o then p else 0 := by
  induction m generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : i = l
    · subst h; simp only [↓reduceIte]
    · have hne : i.val ≠ l.val := fun hv => h (Fin.ext hv)
      have hne2 : i.val ≠ l.val + o := by omega
      simp only [h, hne, hne2, ↓reduceIte]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases hi : i.val + 1 < o
    · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin o)]
      · simp only [companionRad, ↓reduceIte, one_mul]
        rw [ih (by omega) ⟨i.val + 1, hi⟩]
        simp only [show i.val + 1 + n = i.val + (n + 1) by omega]
      · intro r _ hr
        have hne1 : ¬ (i.val + 1 = r.val) := fun h => hr (Fin.ext h.symm)
        have hne2 : ¬ (i.val + 1 = o ∧ r.val = 0) := fun h => by omega
        simp only [companionRad, hne1, hne2, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hieq : i.val + 1 = o := by omega
      rw [Finset.sum_eq_single (⟨0, ho⟩ : Fin o)]
      · simp only [companionRad, hieq, show ¬ (o = 0) by omega, and_self, ↓reduceIte]
        rw [ih (by omega) ⟨0, ho⟩]
        simp only [zero_add, show ¬ (n = l.val + o) by omega,
            show ¬ (i.val + (n + 1) = l.val) by omega,
            show (i.val + (n + 1) = l.val + o) ↔ (n = l.val) by omega, ↓reduceIte]
        split_ifs <;> ring
      · intro r _ hr
        have hne1 : ¬ (i.val + 1 = r.val) := by omega
        have hne2 : ¬ (i.val + 1 = o ∧ r.val = 0) := fun h => hr (Fin.ext h.2)
        simp only [companionRad, hne1, hne2, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h


/-! ### Pillar 2: Companion-Matrix Defect Determinants & Linear-Fraction `Ω(o)`-Swap Exclusions -/


/-- **General `(p, q)` Equal-Valley 2-Circuit Exact Divisibility Theorem:** -/
theorem collatz_equal_valley_two_circuit_divisibility
    (p q r s₀ s₁ : ℕ) (hp : 2 ≤ p) (_hq : 1 ≤ q) (hcop_pq : Nat.Coprime p q)
    (hr : 1 ≤ r) (hs₀ : 1 ≤ s₀) (hs : s₀ ≤ s₁)
    (hpk : q ^ (2 * r) < p ^ (2 * r + s₀ + s₁)) :
    (∀ M : ℕ, (M : ℤ) ∣ ((p : ℤ) ^ (2 * r + s₀ + s₁) - (q : ℤ) ^ (2 * r)) →
      (M : ℤ) ∣ (((q : ℤ) ^ r - (p : ℤ) ^ r) * ((q : ℤ) ^ r + (p : ℤ) ^ (r + s₀))) →
      M ∣ (p ^ (s₁ - s₀) - 1) * (p ^ (s₀ + s₁) - 1)) ∧
    (p = 2 → q = 3 → s₀ < s₁ →
      (2 ^ (2 * r + s₀ + s₁) - 3 ^ (2 * r)) ∣ ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀))) →
      2 ^ (2 * r + s₀ + s₁) - 3 ^ (2 * r) ≤ (2 ^ (s₁ - s₀) - 1) * (2 ^ (s₀ + s₁) - 1)) := by
  have hpart1 : ∀ M : ℕ, (M : ℤ) ∣ ((p : ℤ) ^ (2 * r + s₀ + s₁) - (q : ℤ) ^ (2 * r)) →
      (M : ℤ) ∣ (((q : ℤ) ^ r - (p : ℤ) ^ r) * ((q : ℤ) ^ r + (p : ℤ) ^ (r + s₀))) →
      M ∣ (p ^ (s₁ - s₀) - 1) * (p ^ (s₀ + s₁) - 1) := by
    intro M hM_D hM_B
    set D : ℤ := (p : ℤ) ^ (2 * r + s₀ + s₁) - (q : ℤ) ^ (2 * r)
    -- Multiply B by (q^r + p^r)(q^r - p^(r + s₀)) to get (q^(2r) - p^(2r))(q^(2r) - p^(2r + 2s₀))
    have hprod_id : (((q : ℤ) ^ r - (p : ℤ) ^ r) * ((q : ℤ) ^ r + (p : ℤ) ^ (r + s₀))) *
        (((q : ℤ) ^ r + (p : ℤ) ^ r) * ((q : ℤ) ^ r - (p : ℤ) ^ (r + s₀))) =
        ((q : ℤ) ^ (2 * r) - (p : ℤ) ^ (2 * r)) * ((q : ℤ) ^ (2 * r) - (p : ℤ) ^ (2 * r + 2 * s₀)) := by
      have hq2 : (q : ℤ) ^ (2 * r) = (q : ℤ) ^ r * (q : ℤ) ^ r := by rw [two_mul, pow_add]
      have hp2 : (p : ℤ) ^ (2 * r) = (p : ℤ) ^ r * (p : ℤ) ^ r := by rw [two_mul, pow_add]
      have hp3 : (p : ℤ) ^ (2 * r + 2 * s₀) = (p : ℤ) ^ (r + s₀) * (p : ℤ) ^ (r + s₀) := by
        rw [show 2 * r + 2 * s₀ = (r + s₀) + (r + s₀) by omega, pow_add]
      rw [hq2, hp2, hp3]; ring
    have hM_prod : (M : ℤ) ∣ ((q : ℤ) ^ (2 * r) - (p : ℤ) ^ (2 * r)) *
        ((q : ℤ) ^ (2 * r) - (p : ℤ) ^ (2 * r + 2 * s₀)) := by
      rw [← hprod_id]; exact dvd_mul_of_dvd_left hM_B _
    -- Replace q^(2r) by p^(2r + s₀ + s₁) - D modulo M
    have hshift : ((p : ℤ) ^ (2 * r + s₀ + s₁) - (p : ℤ) ^ (2 * r)) *
        ((p : ℤ) ^ (2 * r + s₀ + s₁) - (p : ℤ) ^ (2 * r + 2 * s₀)) -
        ((q : ℤ) ^ (2 * r) - (p : ℤ) ^ (2 * r)) *
        ((q : ℤ) ^ (2 * r) - (p : ℤ) ^ (2 * r + 2 * s₀)) =
        D * ((p : ℤ) ^ (2 * r + s₀ + s₁) + (q : ℤ) ^ (2 * r) - (p : ℤ) ^ (2 * r) - (p : ℤ) ^ (2 * r + 2 * s₀)) := by
      dsimp only [D]; ring
    have hM_p : (M : ℤ) ∣ ((p : ℤ) ^ (2 * r + s₀ + s₁) - (p : ℤ) ^ (2 * r)) *
        ((p : ℤ) ^ (2 * r + s₀ + s₁) - (p : ℤ) ^ (2 * r + 2 * s₀)) := by
      have h1 : (M : ℤ) ∣ D * ((p : ℤ) ^ (2 * r + s₀ + s₁) + (q : ℤ) ^ (2 * r) -
          (p : ℤ) ^ (2 * r) - (p : ℤ) ^ (2 * r + 2 * s₀)) := dvd_mul_of_dvd_left hM_D _
      rw [← hshift] at h1
      exact (dvd_sub_left hM_prod).mp h1
    have hfac : ((p : ℤ) ^ (2 * r + s₀ + s₁) - (p : ℤ) ^ (2 * r)) *
        ((p : ℤ) ^ (2 * r + s₀ + s₁) - (p : ℤ) ^ (2 * r + 2 * s₀)) =
        (p : ℤ) ^ (4 * r + 2 * s₀) * (((p : ℤ) ^ (s₁ - s₀) - 1) * ((p : ℤ) ^ (s₀ + s₁) - 1)) := by
      have ha : (p : ℤ) ^ (2 * r + s₀ + s₁) = (p : ℤ) ^ (2 * r) * (p : ℤ) ^ (s₀ + s₁) := by
        rw [show 2 * r + s₀ + s₁ = 2 * r + (s₀ + s₁) by omega, pow_add]
      have hb : (p : ℤ) ^ (2 * r + s₀ + s₁) = (p : ℤ) ^ (2 * r + 2 * s₀) * (p : ℤ) ^ (s₁ - s₀) := by
        rw [show 2 * r + s₀ + s₁ = (2 * r + 2 * s₀) + (s₁ - s₀) by omega, pow_add]
      have hc : (p : ℤ) ^ (4 * r + 2 * s₀) = (p : ℤ) ^ (2 * r) * (p : ℤ) ^ (2 * r + 2 * s₀) := by
        rw [show 4 * r + 2 * s₀ = 2 * r + (2 * r + 2 * s₀) by omega, pow_add]
      rw [hc]
      calc ((p : ℤ) ^ (2 * r + s₀ + s₁) - (p : ℤ) ^ (2 * r)) *
            ((p : ℤ) ^ (2 * r + s₀ + s₁) - (p : ℤ) ^ (2 * r + 2 * s₀))
          = ((p : ℤ) ^ (2 * r) * (p : ℤ) ^ (s₀ + s₁) - (p : ℤ) ^ (2 * r)) *
            ((p : ℤ) ^ (2 * r + 2 * s₀) * (p : ℤ) ^ (s₁ - s₀) - (p : ℤ) ^ (2 * r + 2 * s₀)) := by
              conv_lhs => arg 1; arg 1; rw [ha]
              conv_lhs => arg 2; arg 1; rw [hb]
        _ = (p : ℤ) ^ (2 * r) * (p : ℤ) ^ (2 * r + 2 * s₀) *
            (((p : ℤ) ^ (s₁ - s₀) - 1) * ((p : ℤ) ^ (s₀ + s₁) - 1)) := by ring
    rw [hfac] at hM_p
    have hM_nat : M ∣ p ^ (4 * r + 2 * s₀) * ((p ^ (s₁ - s₀) - 1) * (p ^ (s₀ + s₁) - 1)) := by
      have h1 : 1 ≤ p ^ (s₁ - s₀) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ p ^ (s₀ + s₁) := Nat.one_le_pow _ _ (by omega)
      have hcast : ((p ^ (4 * r + 2 * s₀) * ((p ^ (s₁ - s₀) - 1) * (p ^ (s₀ + s₁) - 1)) : ℕ) : ℤ) =
          (p : ℤ) ^ (4 * r + 2 * s₀) * (((p : ℤ) ^ (s₁ - s₀) - 1) * ((p : ℤ) ^ (s₀ + s₁) - 1)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_sub h2,
            Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
      rw [← hcast] at hM_p
      exact Int.natCast_dvd_natCast.mp hM_p
    -- M is coprime to p since M ∣ p^(2r + s₀ + s₁) - q^(2r) and Coprime p q
    have hcop_p_M : Nat.Coprime p M := by
      apply Nat.coprime_of_dvd'
      intro t ht htp htM
      have htD : (t : ℤ) ∣ D := dvd_trans (Int.natCast_dvd_natCast.mpr htM) hM_D
      have htpk : (t : ℤ) ∣ (p : ℤ) ^ (2 * r + s₀ + s₁) :=
        dvd_pow (Int.natCast_dvd_natCast.mpr htp) (by omega)
      have htq2r : (t : ℤ) ∣ (q : ℤ) ^ (2 * r) := (dvd_sub_right htpk).mp htD
      have htq2r_nat : t ∣ q ^ (2 * r) := by exact_mod_cast htq2r
      have htq : t ∣ q := ht.dvd_of_dvd_pow htq2r_nat
      have h1 := Nat.dvd_gcd htp htq
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop_pq] at h1; exact h1
    exact (hcop_p_M.symm.pow_right (4 * r + 2 * s₀)).dvd_of_dvd_mul_left hM_nat
  refine ⟨hpart1, ?_⟩
  rintro rfl rfl hs_lt hdvd
  set M : ℕ := 2 ^ (2 * r + s₀ + s₁) - 3 ^ (2 * r)
  have hM_D : (M : ℤ) ∣ ((2 : ℤ) ^ (2 * r + s₀ + s₁) - (3 : ℤ) ^ (2 * r)) := by
    have hcast : (M : ℤ) = (2 : ℤ) ^ (2 * r + s₀ + s₁) - (3 : ℤ) ^ (2 * r) := by
      dsimp only [M]; rw [Nat.cast_sub (le_of_lt hpk)]; push_cast; rfl
    rw [hcast]
  have hM_B : (M : ℤ) ∣ (((3 : ℤ) ^ r - (2 : ℤ) ^ r) * ((3 : ℤ) ^ r + (2 : ℤ) ^ (r + s₀))) := by
    have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by omega) r
    have hcast : (((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀)) : ℕ) : ℤ) =
        ((3 : ℤ) ^ r - (2 : ℤ) ^ r) * ((3 : ℤ) ^ r + (2 : ℤ) ^ (r + s₀)) := by
      rw [Nat.cast_mul, Nat.cast_sub h2le3, Nat.cast_add]; push_cast; rfl
    rw [← hcast]
    exact Int.natCast_dvd_natCast.mpr hdvd
  have hdiv := hpart1 M hM_D hM_B
  have hpos1 : 0 < 2 ^ (s₁ - s₀) - 1 := by
    have : 2 ≤ 2 ^ (s₁ - s₀) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s₁ - s₀) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpos2 : 0 < 2 ^ (s₀ + s₁) - 1 := by
    have : 2 ≤ 2 ^ (s₀ + s₁) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s₀ + s₁) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact Nat.le_of_dvd (Nat.mul_pos hpos1 hpos2) hdiv

/-- **Universal Diagonal-Equilibrated Companion-Circulant Hadamard Theorem:** -/
theorem collatz_companion_circulant_equilibrated_hadamard
    {o : ℕ} (ho : 1 ≤ o) (p : ℕ) (hp : 1 ≤ p) (c : Fin o → ℤ) :
    |((∑ j : Fin o, c j • (companionRad o (p : ℤ)) ^ j.val).det : ℝ)| ^ 2 ≤
      (∑ j : Fin o, (c j : ℝ) ^ 2 * (p : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ))) ^ o := by
  set A : Matrix (Fin o) (Fin o) ℤ := ∑ j : Fin o, c j • (companionRad o (p : ℤ)) ^ j.val
  let AR : Matrix (Fin o) (Fin o) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hdetR : AR.det = (A.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) A).symm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have ho_pos : (0 : ℝ) < (o : ℝ) := by exact_mod_cast ho
  let ρ : ℝ := (p : ℝ) ^ ((1 : ℝ) / (o : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hp_pos _
  have hρ_pow_o : ρ ^ o = (p : ℝ) := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
    have h1 : (1 : ℝ) / (o : ℝ) * (o : ℝ) = 1 := one_div_mul_cancel (ne_of_gt ho_pos)
    rw [h1, Real.rpow_one]
  -- Diagonal similarity B = D⁻¹ * AR * D
  let D : Matrix (Fin o) (Fin o) ℝ := Matrix.diagonal (fun i : Fin o => ρ ^ i.val)
  let Dinv : Matrix (Fin o) (Fin o) ℝ := Matrix.diagonal (fun i : Fin o => (ρ ^ i.val)⁻¹)
  let B : Matrix (Fin o) (Fin o) ℝ := Dinv * AR * D
  have hDinv_mul_D : Dinv * D = 1 := by
    dsimp only [Dinv, D]
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin o => (ρ ^ i.val)⁻¹ * ρ ^ i.val) = fun _ => (1 : ℝ) := by
      ext i; exact inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hρ_pos))
    rw [h1, Matrix.diagonal_one]
  have hdetB : B.det = (A.det : ℝ) := by
    dsimp only [B]
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm Dinv.det AR.det, mul_assoc, ← Matrix.det_mul,
        hDinv_mul_D, Matrix.det_one, mul_one, hdetR]
  -- Exact circulant entry formula: B i l = c j_{i,l} * ρ^{j_{i,l}} where j_{i,l} = (l + o - i) % o
  have hB_entry : ∀ i l : Fin o,
      B i l = (c ⟨(l.val + o - i.val) % o, Nat.mod_lt _ (by omega)⟩ : ℝ) *
        ρ ^ ((l.val + o - i.val) % o) := by
    intro i l
    have hB_mul : B i l = (ρ ^ i.val)⁻¹ * AR i l * ρ ^ l.val := by
      dsimp only [B, Dinv, D]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hB_mul]
    set j₀ : Fin o := ⟨(l.val + o - i.val) % o, Nat.mod_lt _ (by omega)⟩
    have hAR_entry : AR i l = (c j₀ : ℝ) * (((companionRad o (p : ℤ)) ^ j₀.val) i l : ℝ) := by
      dsimp only [AR, A]
      rw [Matrix.map_apply, Matrix.sum_apply, Int.cast_sum]
      rw [Finset.sum_eq_single j₀]
      · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
      · intro j _ hne
        simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
        rw [companionRad_pow_apply ho (p : ℤ) j.val j.isLt i l]
        have h1 : ¬ (i.val + j.val = l.val) := by
          intro h
          apply hne; apply Fin.ext; dsimp only [j₀]
          have : l.val + o - i.val = j.val + o := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have h2 : ¬ (i.val + j.val = l.val + o) := by
          intro h
          apply hne; apply Fin.ext; dsimp only [j₀]
          have : l.val + o - i.val = j.val := by omega
          rw [this, Nat.mod_eq_of_lt j.isLt]
        simp only [h1, h2, ↓reduceIte, Int.cast_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hAR_entry, companionRad_pow_apply ho (p : ℤ) j₀.val j₀.isLt i l]
    by_cases hle : i.val ≤ l.val
    · have hj₀ : j₀.val = l.val - i.val := by
        dsimp only [j₀]
        have : l.val + o - i.val = (l.val - i.val) + o := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have heq1 : i.val + j₀.val = l.val := by omega
      simp only [heq1, ↓reduceIte, Int.cast_one, mul_one]
      have hpow : (ρ ^ i.val)⁻¹ * ρ ^ l.val = ρ ^ j₀.val := by
        rw [show l.val = i.val + j₀.val by omega, pow_add, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hρ_pos)), one_mul]
      calc (ρ ^ i.val)⁻¹ * (c j₀ : ℝ) * ρ ^ l.val
          = (c j₀ : ℝ) * ((ρ ^ i.val)⁻¹ * ρ ^ l.val) := by ring
        _ = (c j₀ : ℝ) * ρ ^ j₀.val := by rw [hpow]
    · have hj₀ : j₀.val = l.val + o - i.val := by
        dsimp only [j₀]
        exact Nat.mod_eq_of_lt (by omega)
      have heq2 : i.val + j₀.val = l.val + o := by omega
      have hne1' : ¬ (l.val + o = l.val) := by omega
      simp only [heq2, hne1', ↓reduceIte, Int.cast_natCast]
      have hpow : (ρ ^ i.val)⁻¹ * (p : ℝ) * ρ ^ l.val = ρ ^ j₀.val := by
        rw [← hρ_pow_o, mul_assoc, ← pow_add, show o + l.val = i.val + j₀.val by omega,
            pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hρ_pos)), one_mul]
      calc (ρ ^ i.val)⁻¹ * ((c j₀ : ℝ) * (p : ℝ)) * ρ ^ l.val
          = (c j₀ : ℝ) * ((ρ ^ i.val)⁻¹ * (p : ℝ) * ρ ^ l.val) := by ring
        _ = (c j₀ : ℝ) * ρ ^ j₀.val := by rw [hpow]
  -- Every row of B has squared Euclidean norm ∑ j, (c j)^2 * p^(2*j/o)
  have hrow_sq : ∀ i : Fin o,
      ‖WithLp.toLp 2 (B i)‖ ^ 2 =
        ∑ j : Fin o, (c j : ℝ) ^ 2 * (p : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ)) := by
    intro i
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ l : Fin o, (B i l) ^ 2 = _
    let e : Fin o ≃ Fin o :=
      { toFun := fun l => ⟨(l.val + o - i.val) % o, Nat.mod_lt _ (by omega)⟩
        invFun := fun j => ⟨(j.val + i.val) % o, Nat.mod_lt _ (by omega)⟩
        left_inv := fun l => by
          apply Fin.ext; dsimp only
          have h1 : ((l.val + o - i.val) % o + i.val) % o = (l.val + o - i.val + i.val) % o := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1, show l.val + o - i.val + i.val = l.val + o by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]
        right_inv := fun j => by
          apply Fin.ext; dsimp only
          by_cases hlt : j.val + i.val < o
          · rw [Nat.mod_eq_of_lt hlt, show j.val + i.val + o - i.val = j.val + o by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · have hmod : (j.val + i.val) % o = j.val + i.val - o := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show j.val + i.val - o + o - i.val = j.val by omega, Nat.mod_eq_of_lt j.isLt] }
    have hsum_e : ∑ l : Fin o, (B i l) ^ 2 = ∑ l : Fin o, ((c (e l) : ℝ) * ρ ^ (e l).val) ^ 2 := by
      apply Finset.sum_congr rfl; intro l _; rw [hB_entry i l]; rfl
    rw [hsum_e, Equiv.sum_comp e (fun j : Fin o => ((c j : ℝ) * ρ ^ j.val) ^ 2)]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_pow]
    congr 1
    rw [← pow_mul]
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
    congr 1; push_cast; ring
  -- Apply Hadamard's inequality to B
  have hH := Matrix.abs_det_le_prod_norm_toLp B
  rw [hdetB] at hH
  have hsq : |(A.det : ℝ)| ^ 2 ≤ ∏ i : Fin o, ‖WithLp.toLp 2 (B i)‖ ^ 2 := by
    have hsq_p : (∏ i : Fin o, ‖WithLp.toLp 2 (B i)‖) ^ 2 = ∏ i : Fin o, ‖WithLp.toLp 2 (B i)‖ ^ 2 :=
      (Finset.prod_pow Finset.univ 2 (fun i : Fin o => ‖WithLp.toLp 2 (B i)‖)).symm
    rw [← hsq_p]
    exact pow_le_pow_left₀ (abs_nonneg _) hH 2
  simp_rw [hrow_sq, Finset.prod_const, Finset.card_fin] at hsq
  exact hsq

/-- **Universal Mod-2 Nonvanishing of Companion-Matrix Defect Determinants:** -/
theorem collatz_mod2_defect_det_nonvanishing
    {o : ℕ} (ho : 1 ≤ o) (c : Fin o → ℤ) (hc0 : c ⟨0, ho⟩ % 2 = 1) :
    (∑ j : Fin o, c j • (companionRad o 2) ^ j.val).det ≠ 0 := by
  set A : Matrix (Fin o) (Fin o) ℤ := ∑ j : Fin o, c j • (companionRad o 2) ^ j.val
  intro h0
  let A2 : Matrix (Fin o) (Fin o) (ZMod 2) := A.map (Int.cast : ℤ → ZMod 2)
  have hA2_det0 : A2.det = 0 := by
    have : A2.det = (A.det : ZMod 2) := (RingHom.map_det (Int.castRingHom (ZMod 2)) A).symm
    rw [this, h0, Int.cast_zero]
  have hupper : A2.BlockTriangular id := by
    intro i l hlt
    have hlt_val : l.val < i.val := hlt
    dsimp only [A2, A]
    rw [Matrix.map_apply, Matrix.sum_apply, Int.cast_sum]
    apply Finset.sum_eq_zero; intro j _
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    rw [companionRad_pow_apply ho 2 j.val j.isLt i l]
    have h1 : ¬ (i.val + j.val = l.val) := by omega
    simp only [h1, ↓reduceIte]
    split_ifs
    · have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [h2, mul_zero]
    · simp
  have hdiag : ∀ i : Fin o, A2 i i = 1 := by
    intro i
    dsimp only [A2, A]
    rw [Matrix.map_apply, Matrix.sum_apply, Int.cast_sum]
    rw [Finset.sum_eq_single (⟨0, ho⟩ : Fin o)]
    · simp only [Matrix.smul_apply, smul_eq_mul, pow_zero, Matrix.one_apply_eq, mul_one]
      have hmod : c ⟨0, ho⟩ = 2 * (c ⟨0, ho⟩ / 2) + 1 := by omega
      rw [hmod]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    · intro j _ hne
      simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
      rw [companionRad_pow_apply ho 2 j.val j.isLt i i]
      have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
      simp only [show ¬ (i.val + j.val = i.val) by omega,
          show ¬ (i.val + j.val = i.val + o) by omega, ↓reduceIte, Int.cast_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA2_det1 : A2.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    exact Finset.prod_eq_one (fun i _ => hdiag i)
  rw [hA2_det1] at hA2_det0
  exact one_ne_zero hA2_det0

/-- **Two-Block `Ω(o)`-Swap Exclusion for `3x + 1` (Including 100% Unconditional Non-Minimal-`k` Exclusion):** -/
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
  have ho1 : 1 ≤ o := by omega
  set C : Matrix (Fin o) (Fin o) ℤ := companionRad o 2
  set A : Matrix (Fin o) (Fin o) ℤ := 1 - C ^ a₁ + C ^ (b₁ + 1) - C ^ a₂ + C ^ (b₂ + 1)
  let c : Fin o → ℤ := fun j =>
    if j.val = 0 then 1
    else if j.val = a₁ then -1
    else if j.val = b₁ + 1 then 1
    else if j.val = a₂ then -1
    else if j.val = b₂ + 1 then 1
    else 0
  let j0 : Fin o := ⟨0, ho1⟩
  let j1 : Fin o := ⟨a₁, by omega⟩
  let j2 : Fin o := ⟨b₁ + 1, by omega⟩
  let j3 : Fin o := ⟨a₂, by omega⟩
  let j4 : Fin o := ⟨b₂ + 1, hb₂⟩
  have hsum_c : ∑ j : Fin o, c j • C ^ j.val = A := by
    have hsub : ({j0, j1, j2, j3, j4} : Finset (Fin o)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hne0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hne1 : j.val ≠ a₁ := fun h => hj.2.1 (Fin.ext h)
      have hne2 : j.val ≠ b₁ + 1 := fun h => hj.2.2.1 (Fin.ext h)
      have hne3 : j.val ≠ a₂ := fun h => hj.2.2.2.1 (Fin.ext h)
      have hne4 : j.val ≠ b₂ + 1 := fun h => hj.2.2.2.2 (Fin.ext h)
      simp only [c, hne0, hne1, hne2, hne3, hne4, ↓reduceIte, zero_smul])]
    have hd01 : j0 ≠ j1 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j1] at this; omega
    have hd02 : j0 ≠ j2 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j2] at this; omega
    have hd03 : j0 ≠ j3 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j3] at this; omega
    have hd04 : j0 ≠ j4 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j4] at this; omega
    have hd12 : j1 ≠ j2 := fun h => by have := congr_arg Fin.val h; dsimp [j1, j2] at this; omega
    have hd13 : j1 ≠ j3 := fun h => by have := congr_arg Fin.val h; dsimp [j1, j3] at this; omega
    have hd14 : j1 ≠ j4 := fun h => by have := congr_arg Fin.val h; dsimp [j1, j4] at this; omega
    have hd23 : j2 ≠ j3 := fun h => by have := congr_arg Fin.val h; dsimp [j2, j3] at this; omega
    have hd24 : j2 ≠ j4 := fun h => by have := congr_arg Fin.val h; dsimp [j2, j4] at this; omega
    have hd34 : j3 ≠ j4 := fun h => by have := congr_arg Fin.val h; dsimp [j3, j4] at this; omega
    rw [Finset.sum_insert (by simp [hd01, hd02, hd03, hd04]),
        Finset.sum_insert (by simp [hd12, hd13, hd14]),
        Finset.sum_insert (by simp [hd23, hd24]),
        Finset.sum_insert (by simp [hd34]),
        Finset.sum_singleton]
    have hc0 : c j0 = 1 := by simp [c, j0]
    have hc1 : c j1 = -1 := by simp [c, j1, show a₁ ≠ 0 by omega]
    have hc2 : c j2 = 1 := by simp [c, j2, show b₁ + 1 ≠ a₁ by omega]
    have hc3 : c j3 = -1 := by
      simp [c, j3, show a₂ ≠ 0 by omega, show a₂ ≠ a₁ by omega, show a₂ ≠ b₁ + 1 by omega]
    have hc4 : c j4 = 1 := by
      simp [c, j4, show b₂ + 1 ≠ a₁ by omega, show b₂ + 1 ≠ a₂ by omega]
    rw [hc0, hc1, hc2, hc3, hc4]
    simp only [j0, j1, j2, j3, j4, pow_zero, one_smul, neg_smul, A]
    abel
  -- Part 1: Nonvanishing from Theorem 47
  have hdet_ne : A.det ≠ 0 := by
    rw [← hsum_c]
    exact collatz_mod2_defect_det_nonvanishing ho1 c (by simp [c])
  -- Equilibrated Hadamard bound from Theorem 46
  have hhad : |(A.det : ℝ)| ^ 2 ≤ (1 + 4 * (2 : ℝ) ^ ((2 * ((b₂ + 1 : ℕ) : ℝ)) / (o : ℝ))) ^ o := by
    have hH := collatz_companion_circulant_equilibrated_hadamard ho1 2 (by omega) c
    change |((∑ j : Fin o, c j • C ^ j.val).det : ℝ)| ^ 2 ≤ _ at hH
    rw [hsum_c] at hH
    have hsum_le : ∑ j : Fin o, (c j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ)) ≤
        1 + 4 * (2 : ℝ) ^ ((2 * ((b₂ + 1 : ℕ) : ℝ)) / (o : ℝ)) := by
      have hsub : ({j0, j1, j2, j3, j4} : Finset (Fin o)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun j _ hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
        have hne1 : j.val ≠ a₁ := fun h => hj.2.1 (Fin.ext h)
        have hne2 : j.val ≠ b₁ + 1 := fun h => hj.2.2.1 (Fin.ext h)
        have hne3 : j.val ≠ a₂ := fun h => hj.2.2.2.1 (Fin.ext h)
        have hne4 : j.val ≠ b₂ + 1 := fun h => hj.2.2.2.2 (Fin.ext h)
        simp only [c, hne0, hne1, hne2, hne3, hne4, ↓reduceIte, Int.cast_zero, zero_pow (by omega : 2 ≠ 0), zero_mul])]
      have hd01 : j0 ≠ j1 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j1] at this; omega
      have hd02 : j0 ≠ j2 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j2] at this; omega
      have hd03 : j0 ≠ j3 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j3] at this; omega
      have hd04 : j0 ≠ j4 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j4] at this; omega
      have hd12 : j1 ≠ j2 := fun h => by have := congr_arg Fin.val h; dsimp [j1, j2] at this; omega
      have hd13 : j1 ≠ j3 := fun h => by have := congr_arg Fin.val h; dsimp [j1, j3] at this; omega
      have hd14 : j1 ≠ j4 := fun h => by have := congr_arg Fin.val h; dsimp [j1, j4] at this; omega
      have hd23 : j2 ≠ j3 := fun h => by have := congr_arg Fin.val h; dsimp [j2, j3] at this; omega
      have hd24 : j2 ≠ j4 := fun h => by have := congr_arg Fin.val h; dsimp [j2, j4] at this; omega
      have hd34 : j3 ≠ j4 := fun h => by have := congr_arg Fin.val h; dsimp [j3, j4] at this; omega
      rw [Finset.sum_insert (by simp [hd01, hd02, hd03, hd04]),
          Finset.sum_insert (by simp [hd12, hd13, hd14]),
          Finset.sum_insert (by simp [hd23, hd24]),
          Finset.sum_insert (by simp [hd34]),
          Finset.sum_singleton]
      have hsq1 : (c j0 : ℝ) ^ 2 = 1 := by simp [c, j0]
      have hsq2 : (c j1 : ℝ) ^ 2 = 1 := by simp [c, j1, show a₁ ≠ 0 by omega]
      have hsq3 : (c j2 : ℝ) ^ 2 = 1 := by simp [c, j2, show b₁ + 1 ≠ a₁ by omega]
      have hsq4 : (c j3 : ℝ) ^ 2 = 1 := by
        simp [c, j3, show a₂ ≠ 0 by omega, show a₂ ≠ a₁ by omega, show a₂ ≠ b₁ + 1 by omega]
      have hsq5 : (c j4 : ℝ) ^ 2 = 1 := by
        simp [c, j4, show b₂ + 1 ≠ a₁ by omega, show b₂ + 1 ≠ a₂ by omega]
      rw [hsq1, hsq2, hsq3, hsq4, hsq5]
      simp only [one_mul, Nat.cast_ofNat, j0, j1, j2, j3, j4, Nat.cast_zero, mul_zero, zero_div,
          Real.rpow_zero]
      have ho_pos : (0 : ℝ) < (o : ℝ) := by exact_mod_cast ho1
      have hle_exp : ∀ m : ℕ, m ≤ b₂ + 1 →
          (2 : ℝ) ^ ((2 * (m : ℝ)) / (o : ℝ)) ≤ (2 : ℝ) ^ ((2 * ((b₂ + 1 : ℕ) : ℝ)) / (o : ℝ)) := by
        intro m hm
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply div_le_div_of_nonneg_right _ (le_of_lt ho_pos)
        have : (m : ℝ) ≤ ((b₂ + 1 : ℕ) : ℝ) := by exact_mod_cast hm
        linarith
      have h1 := hle_exp a₁ (by omega)
      have h2 := hle_exp (b₁ + 1) (by omega)
      have h3 := hle_exp a₂ (by omega)
      linarith
    have hsum_nn : 0 ≤ ∑ j : Fin o, (c j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ)) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
    exact le_trans hH (pow_le_pow_left₀ hsum_nn hsum_le o)
  -- Part 2: Divisibility + telescoping 2 blocks
  have hpart2 : (2 ^ k - 3 ^ o) ∣
      (∑ r : Fin o, 3 ^ (o - 1 - r.val) *
        2 ^ ((r.val * k) / o +
          if (a₁ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₁) ∨
             (a₂ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₂) then 1 else 0)) →
      ((2 ^ k - 3 ^ o : ℕ) : ℝ) ^ 2 ≤
        (1 + 4 * (2 : ℝ) ^ ((2 * ((b₂ + 1 : ℕ) : ℝ)) / (o : ℝ))) ^ o := by
    intro hdvd
    let δ : Fin o → ℕ := fun r =>
      if (a₁ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₁) ∨
         (a₂ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₂) then 1 else 0
    have hdvd_det := collatz_companion_defect_det_dvd ho1 2 3 k le_rfl (by omega) (by decide) hk hcop_ok hpk δ
    rw [Nat.gcd_eq_left hdvd] at hdvd_det
    have hbij : Function.Bijective (fun r : Fin o => (⟨o - 1 - (r.val * k) % o, by omega⟩ : Fin o)) := by
      apply Finite.injective_iff_bijective.mp
      intro r₁ r₂ h
      have hv : o - 1 - (r₁.val * k) % o = o - 1 - (r₂.val * k) % o := congr_arg Fin.val h
      have hlt1 : (r₁.val * k) % o < o := Nat.mod_lt _ (by omega)
      have hlt2 : (r₂.val * k) % o < o := Nat.mod_lt _ (by omega)
      have hmod : (r₁.val * k) % o = (r₂.val * k) % o := by omega
      have hcancel : r₁.val ≡ r₂.val [MOD o] := Nat.ModEq.cancel_right_of_coprime hcop_ok hmod
      exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hcancel; exact hcancel)
    let e : Fin o ≃ Fin o := Equiv.ofBijective _ hbij
    have hmat_eq : (((2 : ℤ) - 1) • (1 : Matrix (Fin o) (Fin o) ℤ) +
        (C - 1) * ∑ r : Fin o, ((2 : ℤ) ^ (δ r) - 1) • C ^ (o - 1 - (r.val * k) % o)) = A := by
      have hsum_e : ∑ r : Fin o, ((2 : ℤ) ^ (δ r) - 1) • C ^ (o - 1 - (r.val * k) % o) =
          ∑ j : Fin o, ((if a₁ ≤ j.val ∧ j.val ≤ b₁ then C ^ j.val else 0) +
                        (if a₂ ≤ j.val ∧ j.val ≤ b₂ then C ^ j.val else 0)) := by
        have h1 : ∀ r : Fin o, ((2 : ℤ) ^ (δ r) - 1) • C ^ (o - 1 - (r.val * k) % o) =
            (if a₁ ≤ (e r).val ∧ (e r).val ≤ b₁ then C ^ (e r).val else 0) +
            (if a₂ ≤ (e r).val ∧ (e r).val ≤ b₂ then C ^ (e r).val else 0) := by
          intro r
          have hev : (e r).val = o - 1 - (r.val * k) % o := rfl
          rw [hev]; dsimp only [δ]
          by_cases h1 : a₁ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₁
          · have h2 : ¬ (a₂ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₂) := by omega
            simp only [h1, h2, and_self, true_or, ↓reduceIte, pow_one, show (2 : ℤ) - 1 = 1 by norm_num, one_smul, add_zero]
          · by_cases h2 : a₂ ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ b₂
            · simp only [h1, h2, and_self, or_true, ↓reduceIte, pow_one, show (2 : ℤ) - 1 = 1 by norm_num, one_smul, zero_add]
            · simp only [h1, h2, or_self, ↓reduceIte, pow_zero, sub_self, zero_smul, add_zero]
        simp_rw [h1]
        exact Equiv.sum_comp e (fun j : Fin o =>
          (if a₁ ≤ j.val ∧ j.val ≤ b₁ then C ^ j.val else 0) +
          (if a₂ ≤ j.val ∧ j.val ≤ b₂ then C ^ j.val else 0))
      have htel_block : ∀ u v : ℕ, 1 ≤ u → u ≤ v → v + 1 < o →
          (C - 1) * ∑ j : Fin o, (if u ≤ j.val ∧ j.val ≤ v then C ^ j.val else 0) = C ^ (v + 1) - C ^ u := by
        intro u v hu huv hvo
        have hsr : ∑ j : Fin o, (if u ≤ j.val ∧ j.val ≤ v then C ^ j.val else 0) =
            ∑ t ∈ Finset.range (v + 1 - u), C ^ (u + t) := by
          rw [Fin.sum_univ_eq_sum_range (fun j => if u ≤ j ∧ j ≤ v then C ^ j else 0) o]
          have hsplit : Finset.range o = Finset.range (u + (v + 1 - u) + (o - v - 1)) := by congr 1; omega
          rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
          have hz1 : ∑ x ∈ Finset.range u, (if u ≤ x ∧ x ≤ v then C ^ x else 0) = 0 :=
            Finset.sum_eq_zero (fun x hx => by have := Finset.mem_range.mp hx; simp only [show ¬ (u ≤ x ∧ x ≤ v) by omega, ↓reduceIte])
          have hz3 : ∑ x ∈ Finset.range (o - v - 1), (if u ≤ u + (v + 1 - u) + x ∧ u + (v + 1 - u) + x ≤ v then C ^ (u + (v + 1 - u) + x) else 0) = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp only [show ¬ (u ≤ u + (v + 1 - u) + x ∧ u + (v + 1 - u) + x ≤ v) by omega, ↓reduceIte])
          have hmid : ∑ t ∈ Finset.range (v + 1 - u), (if u ≤ u + t ∧ u + t ≤ v then C ^ (u + t) else 0) =
              ∑ t ∈ Finset.range (v + 1 - u), C ^ (u + t) :=
            Finset.sum_congr rfl (fun t ht => by
              have := Finset.mem_range.mp ht
              simp only [show u ≤ u + t by omega, show u + t ≤ v by omega, and_self, ↓reduceIte])
          rw [hz1, hz3, hmid, zero_add, add_zero]
        rw [hsr, Finset.mul_sum]
        have hterm : ∀ t : ℕ, (C - 1) * C ^ (u + t) = C ^ (u + (t + 1)) - C ^ (u + t) := by
          intro t; rw [sub_mul, one_mul, show u + (t + 1) = (u + t) + 1 by omega, pow_succ']
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun t => C ^ (u + t)) (v + 1 - u), add_zero,
            show u + (v + 1 - u) = v + 1 by omega]
      rw [hsum_e, Finset.sum_add_distrib, mul_add,
          htel_block a₁ b₁ ha₁ hab₁ (by omega), htel_block a₂ b₂ (by omega) hab₂ hb₂]
      dsimp only [A]
      rw [show (2 : ℤ) - 1 = 1 by norm_num, one_smul]
      abel
    simp only [Nat.cast_ofNat] at hdvd_det
    rw [hmat_eq] at hdvd_det
    have hle_abs : ((2 ^ k - 3 ^ o : ℕ) : ℝ) ≤ |(A.det : ℝ)| := by
      have h1 : (2 ^ k - 3 ^ o : ℕ) ≤ Int.natAbs A.det :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) (Int.natCast_dvd.mp hdvd_det)
      have h2 : ((2 ^ k - 3 ^ o : ℕ) : ℝ) ≤ ((Int.natAbs A.det : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((Int.natAbs A.det : ℕ) : ℝ) = |(A.det : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [← h3]; exact h2
    exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hle_abs 2) hhad
  refine ⟨hdet_ne, hpart2, ?_⟩
  -- Part 3: Unconditional exclusion when 2 * 3^o ≤ 2^k and b₂ + 1 ≤ 2*o - k
  intro hnonmin hb2_le hdvd
  have hbound := hpart2 hdvd
  have hD_ge : (3 : ℝ) ^ o ≤ ((2 ^ k - 3 ^ o : ℕ) : ℝ) := by
    have : 3 ^ o ≤ 2 ^ k - 3 ^ o := by omega
    exact_mod_cast this
  have hD_sq_ge : (9 : ℝ) ^ o ≤ ((2 ^ k - 3 ^ o : ℕ) : ℝ) ^ 2 := by
    calc (9 : ℝ) ^ o = ((3 : ℝ) ^ o) ^ 2 := by
          rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      _ ≤ ((2 ^ k - 3 ^ o : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hD_ge 2
  -- Show 2^(2*(b₂+1)/o) < 16/9, so 1 + 4 * 2^(2*(b₂+1)/o) < 73/9 < 9
  have hrpow_lt : (2 : ℝ) ^ ((2 * ((b₂ + 1 : ℕ) : ℝ)) / (o : ℝ)) < 16 / 9 := by
    have ho_pos : (0 : ℝ) < (o : ℝ) := by exact_mod_cast ho1
    have hpow_lt : ((2 : ℝ) ^ ((2 * ((b₂ + 1 : ℕ) : ℝ)) / (o : ℝ))) ^ o < (16 / 9 : ℝ) ^ o := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          div_mul_cancel₀ _ (ne_of_gt ho_pos), show (2 : ℝ) * ((b₂ + 1 : ℕ) : ℝ) = ((2 * (b₂ + 1) : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have h2k_ge : (2 : ℝ) * (3 : ℝ) ^ o ≤ (2 : ℝ) ^ k := by exact_mod_cast hnonmin
      have h2_2k_ge : 4 * (9 : ℝ) ^ o ≤ (2 : ℝ) ^ (2 * k) := by
        have h1 : ((2 : ℝ) * (3 : ℝ) ^ o) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2k_ge 2
        calc 4 * (9 : ℝ) ^ o = ((2 : ℝ) * (3 : ℝ) ^ o) ^ 2 := by
              rw [mul_pow, show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 o, pow_mul]; norm_num
          _ ≤ ((2 : ℝ) ^ k) ^ 2 := h1
          _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have h2_b2 : (2 : ℝ) ^ (2 * (b₂ + 1)) * (2 : ℝ) ^ (2 * k) ≤ (16 : ℝ) ^ o := by
        rw [← pow_add]
        calc (2 : ℝ) ^ (2 * (b₂ + 1) + 2 * k)
            ≤ (2 : ℝ) ^ (4 * o) := by
              apply pow_le_pow_right₀ (by norm_num); omega
          _ = (16 : ℝ) ^ o := by rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
      rw [div_pow, lt_div_iff₀ (by positivity)]
      have hpos9 : (0 : ℝ) < (9 : ℝ) ^ o := by positivity
      have h2_b2_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (b₂ + 1)) := by positivity
      nlinarith
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge o
    linarith
  have hbase_lt : 1 + 4 * (2 : ℝ) ^ ((2 * ((b₂ + 1 : ℕ) : ℝ)) / (o : ℝ)) < 9 := by linarith
  have hpow_lt9 : (1 + 4 * (2 : ℝ) ^ ((2 * ((b₂ + 1 : ℕ) : ℝ)) / (o : ℝ))) ^ o < (9 : ℝ) ^ o :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
  linarith

/-- **Unconditional Exclusion of ALL Non-Minimal-`k` Equal-Valley 2-Circuits for Classical `3x + 1`
(Even OR Odd `k`, Zero Baker, Zero Rhin, Zero Computation):** -/
theorem collatz_no_nonminimal_k_equal_valley_two_circuit
    (r k s₀ s₁ : ℕ) (hr : 1 ≤ r) (hpk : 2 * 3 ^ (2 * r) ≤ 2 ^ k)
    (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (hne : s₀ ≠ s₁) (hsum : 2 * r + s₀ + s₁ = k) :
    ¬ ((2 ^ k - 3 ^ (2 * r)) ∣ ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀)))) := by
  have hlt : 3 ^ (2 * r) < 2 ^ k := by
    have : 1 ≤ 3 ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
    omega
  have hk_ge4 : 4 ≤ k := by
    have h1 : 9 ≤ 3 ^ (2 * r) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    by_contra hlt4
    have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- Core WLOG lemma for s₀ < s₁
  have hwlog : ∀ a b : ℕ, 1 ≤ a → a < b → 2 * r + a + b = k →
      ¬ ((2 ^ k - 3 ^ (2 * r)) ∣ ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + a)))) := by
    intro a b ha hab hsum' hdvd
    have hD_ge : 2 ^ (k - 1) ≤ 2 ^ k - 3 ^ (2 * r) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      omega
    by_cases hcase : k ≤ 4 * r + 1
    · -- Case 1: k ≤ 4r + 1 — apply Theorem 44 Part 2
      have hdiv_bound := (collatz_equal_valley_two_circuit_divisibility 2 3 r a b
        le_rfl (by omega) (by decide) hr ha (le_of_lt hab) (by rw [hsum']; exact hlt)).2
        rfl rfl hab (by rw [hsum']; exact hdvd)
      rw [hsum'] at hdiv_bound
      have hlt_rhs : (2 ^ (b - a) - 1) * (2 ^ (a + b) - 1) < 2 ^ (k - 1) := by
        have h1 : 2 ^ (b - a) - 1 < 2 ^ (b - a) := by
          have : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow _ _ (by omega); omega
        have h2 : 2 ^ (a + b) - 1 < 2 ^ (a + b) := by
          have : 1 ≤ 2 ^ (a + b) := Nat.one_le_pow _ _ (by omega); omega
        have h3 : (2 ^ (b - a) - 1) * (2 ^ (a + b) - 1) < 2 ^ (b - a) * 2 ^ (a + b) :=
          Nat.mul_lt_mul_of_lt_of_lt h1 h2
        have h4 : 2 ^ (b - a) * 2 ^ (a + b) = 2 ^ (2 * b) := by
          rw [← pow_add]; congr 1; omega
        have h5 : 2 ^ (2 * b) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    · -- Case 2: k ≥ 4r + 2 — pure ℕ bound B₀ < 3 * 2^(k-2) < D
      have h3_2r_lt : 3 ^ (2 * r) < 2 ^ (k - 2) := by
        calc 3 ^ (2 * r) < 4 ^ (2 * r) := Nat.pow_lt_pow_left (by omega : 3 < 4) (by omega)
          _ = 2 ^ (4 * r) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
          _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2k_eq : 2 ^ k = 4 * 2 ^ (k - 2) := by
        calc 2 ^ k = 2 ^ (2 + (k - 2)) := by congr 1; omega
          _ = 2 ^ 2 * 2 ^ (k - 2) := pow_add _ _ _
          _ = 4 * 2 ^ (k - 2) := by norm_num
      have hD_gt : 3 * 2 ^ (k - 2) < 2 ^ k - 3 ^ (2 * r) := by omega
      have hprod_lt : 3 ^ r * 2 ^ (r + a) < 2 * 2 ^ (k - 2) := by
        have hsq : (3 ^ r * 2 ^ (r + a)) * (3 ^ r * 2 ^ (r + a)) < (2 * 2 ^ (k - 2)) * (2 * 2 ^ (k - 2)) := by
          have hl : (3 ^ r * 2 ^ (r + a)) * (3 ^ r * 2 ^ (r + a)) = 3 ^ (2 * r) * 2 ^ (2 * (r + a)) := by
            have h3 : 3 ^ r * 3 ^ r = 3 ^ (2 * r) := by rw [← pow_add]; congr 1; omega
            have h2 : 2 ^ (r + a) * 2 ^ (r + a) = 2 ^ (2 * (r + a)) := by rw [← pow_add]; congr 1; omega
            calc (3 ^ r * 2 ^ (r + a)) * (3 ^ r * 2 ^ (r + a))
                = (3 ^ r * 3 ^ r) * (2 ^ (r + a) * 2 ^ (r + a)) := by ring
              _ = 3 ^ (2 * r) * 2 ^ (2 * (r + a)) := by rw [h3, h2]
          have hr' : (2 * 2 ^ (k - 2)) * (2 * 2 ^ (k - 2)) = 2 ^ (k - 2) * 2 ^ k := by
            rw [h2k_eq]; ring
          rw [hl, hr']
          have h2a_le : 2 ^ (2 * (r + a)) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.mul_lt_mul_of_lt_of_le h3_2r_lt h2a_le (by positivity)
        by_contra hge; push Not at hge
        have := Nat.mul_le_mul hge hge
        omega
      have h2lt3 : 2 ^ r < 3 ^ r := Nat.pow_lt_pow_left (by omega : 2 < 3) (by omega)
      have hB_pos : 0 < (3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + a)) :=
        Nat.mul_pos (by omega) (by positivity)
      have hB_lt : (3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + a)) < 3 * 2 ^ (k - 2) := by
        have h1 : (3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + a)) < 3 ^ r * (3 ^ r + 2 ^ (r + a)) := by
          have : 3 ^ r - 2 ^ r < 3 ^ r := by have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega); omega
          exact Nat.mul_lt_mul_of_pos_right this (by positivity)
        have h2 : 3 ^ r * (3 ^ r + 2 ^ (r + a)) = 3 ^ (2 * r) + 3 ^ r * 2 ^ (r + a) := by
          rw [mul_add, ← pow_add, show r + r = 2 * r by omega]
        omega
      exact absurd (Nat.le_of_dvd hB_pos hdvd) (by omega)
  -- Reduce s₀ ≠ s₁ to s₀ < s₁ by cyclic symmetry
  by_cases hlt' : s₀ < s₁
  · exact hwlog s₀ s₁ hs₀ hlt' hsum
  · intro hdvd
    have hgt : s₁ < s₀ := by omega
    set D : ℕ := 2 ^ k - 3 ^ (2 * r)
    have hsym : D ∣ 3 ^ r * ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₁))) := by
      have hid : 2 ^ (r + s₁) * ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀))) =
          3 ^ r * ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₁))) + (3 ^ r - 2 ^ r) * D := by
        have h2k : 2 ^ (r + s₁) * 2 ^ (r + s₀) = 2 ^ k := by
          rw [← pow_add]; congr 1; omega
        have h32r : 3 ^ r * 3 ^ r = 3 ^ (2 * r) := by rw [← pow_add]; congr 1; omega
        have hZ : ((2 ^ (r + s₁) * ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀))) : ℕ) : ℤ) =
            ((3 ^ r * ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₁))) + (3 ^ r - 2 ^ r) * D : ℕ) : ℤ) := by
          dsimp only [D]
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_add, Nat.cast_add, Nat.cast_sub (le_of_lt hlt)]
          have h2kZ : ((2 ^ (r + s₁) : ℕ) : ℤ) * ((2 ^ (r + s₀) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) := by
            exact_mod_cast h2k
          have h32rZ : ((3 ^ r : ℕ) : ℤ) * ((3 ^ r : ℕ) : ℤ) = ((3 ^ (2 * r) : ℕ) : ℤ) := by
            exact_mod_cast h32r
          linear_combination ((3 ^ r - 2 ^ r : ℕ) : ℤ) * (h2kZ - h32rZ)
        exact_mod_cast hZ
      have h1 : D ∣ 2 ^ (r + s₁) * ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀))) := dvd_mul_of_dvd_right hdvd _
      rw [hid] at h1
      exact (Nat.dvd_add_left (dvd_mul_left D _)).mp h1
    have hcop3 : Nat.Coprime 3 D := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro h3D
      have h3_32r : 3 ∣ 3 ^ (2 * r) := dvd_pow_self 3 (by omega)
      have h3_2k : 3 ∣ 2 ^ k := by
        have hadd : D + 3 ^ (2 * r) = 2 ^ k := Nat.sub_add_cancel (le_of_lt hlt)
        exact hadd ▸ dvd_add h3D h3_32r
      have h3_2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_2k
      omega
    have hdvd' : D ∣ (3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₁)) :=
      (hcop3.symm.pow_right r).dvd_of_dvd_mul_left hsym
    exact hwlog s₁ s₀ hs₁ hgt (by omega) hdvd'

/-! ### Round 13: General `(p, q)` Even-`k` 2-Circuit Exclusion, Exponential `x_min` Lower Bound, and Unconditional Equal-Valley 3- & 4-Circuit Exclusions -/

/-- Helper: if `d ∣ a * b`, then `d ∣ Nat.gcd a d * Nat.gcd b d`. -/
private lemma dvd_gcd_mul_gcd_of_dvd_mul {a b d : ℕ} (h : d ∣ a * b) :
    d ∣ Nat.gcd a d * Nat.gcd b d := by
  by_cases hd0 : d = 0
  · subst hd0; rcases mul_eq_zero.mp (zero_dvd_iff.mp h) with rfl | rfl <;> simp
  · have hga : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hd0)
    obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a d
    obtain ⟨d₁, hd₁⟩ := Nat.gcd_dvd_right a d
    have hcop1 : Nat.Coprime a' d₁ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hmul : Nat.gcd a d * Nat.gcd a' d₁ = Nat.gcd a d := by
        rw [← Nat.gcd_mul_left, ← ha', ← hd₁]
      exact (Nat.mul_eq_left (Nat.ne_of_gt hga)).mp hmul
    have hd1_dvd : d₁ ∣ a' * b := by
      have hmul : Nat.gcd a d * d₁ ∣ Nat.gcd a d * (a' * b) := by
        rw [← hd₁, ← mul_assoc, ← ha']; exact h
      exact (Nat.mul_dvd_mul_iff_left hga).mp hmul
    have hd1_dvd_b : d₁ ∣ b := hcop1.symm.dvd_of_dvd_mul_left hd1_dvd
    have hd1_dvd_gcd : d₁ ∣ Nat.gcd b d := Nat.dvd_gcd hd1_dvd_b ⟨Nat.gcd a d, by rw [mul_comm, ← hd₁]⟩
    conv_lhs => rw [hd₁]
    exact Nat.mul_dvd_mul_left _ hd1_dvd_gcd

/-- **General `(p, q)` Unconditional Even-`k` Equal-Valley 2-Circuit Exclusion (`2 ≤ p < q < p^2`):** -/
theorem collatz_general_pq_no_even_k_equal_valley_two_circuit
    (p q r m s₀ s₁ : ℕ) (hp : 2 ≤ p) (hpq : p < q) (hqlt : q < p ^ 2)
    (hcop_pq : Nat.Coprime p q)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hpk : q ^ (2 * r) < p ^ (2 * m))
    (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (hne : s₀ ≠ s₁) (hsum : 2 * r + s₀ + s₁ = 2 * m) :
    ¬ ((p ^ (2 * m) - q ^ (2 * r)) ∣
      (((q ^ r - p ^ r) / (q - p)) * (q ^ r + p ^ (r + s₀)))) := by
  have hqltp : q ^ r < p ^ m := by
    by_contra hle; push Not at hle
    have : p ^ (2 * m) ≤ q ^ (2 * r) := by
      rw [two_mul, pow_add, two_mul, pow_add]; exact Nat.mul_le_mul hle hle
    omega
  have hpleq : p ^ r ≤ q ^ r := Nat.pow_le_pow_left (le_of_lt hpq) r
  have hpltq : p ^ r < q ^ r := Nat.pow_lt_pow_left hpq (by omega)
  have hqp_dvd : (q - p) ∣ (q ^ r - p ^ r) := Nat.sub_dvd_pow_sub_pow q p r
  have hqp_mul : (q - p) * ((q ^ r - p ^ r) / (q - p)) = q ^ r - p ^ r :=
    Nat.mul_div_cancel' hqp_dvd
  -- Core WLOG lemma for a < b
  have hwlog : ∀ a b : ℕ, 1 ≤ a → a < b → 2 * r + a + b = 2 * m →
      ¬ ((p ^ (2 * m) - q ^ (2 * r)) ∣
        (((q ^ r - p ^ r) / (q - p)) * (q ^ r + p ^ (r + a)))) := by
    intro a b ha hab hsum' hdvd
    by_cases hcase : m ≤ 2 * r
    · -- Case 1: m ≤ 2r, work modulo D₂ = p^m + q^r
      set D₂ : ℕ := p ^ m + q ^ r
      have hD₂_dvd_D : D₂ ∣ (p ^ (2 * m) - q ^ (2 * r)) := by
        refine ⟨p ^ m - q ^ r, ?_⟩
        have hZ : (((p ^ (2 * m) - q ^ (2 * r) : ℕ) : ℤ)) = ((D₂ * (p ^ m - q ^ r) : ℕ) : ℤ) := by
          rw [Nat.cast_sub (le_of_lt hpk), Nat.cast_mul, Nat.cast_sub (le_of_lt hqltp)]
          dsimp only [D₂]; rw [Nat.cast_add]
          have hpm : ((p ^ (2 * m) : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) := by
            rw [two_mul, pow_add]; push_cast; rfl
          have hqr : ((q ^ (2 * r) : ℕ) : ℤ) = ((q ^ r : ℕ) : ℤ) * ((q ^ r : ℕ) : ℤ) := by
            rw [two_mul, pow_add]; push_cast; rfl
          rw [hpm, hqr]; ring
        exact_mod_cast hZ
      have hdvd_scaled : (p ^ (2 * m) - q ^ (2 * r)) ∣ ((q ^ r - p ^ r) * (q ^ r + p ^ (r + a))) := by
        rw [← hqp_mul, mul_assoc]; exact dvd_mul_of_dvd_right hdvd _
      have hD₂_dvd_B : D₂ ∣ ((q ^ r - p ^ r) * (q ^ r + p ^ (r + a))) := dvd_trans hD₂_dvd_D hdvd_scaled
      have hD₂_Z : (D₂ : ℤ) ∣ ((q : ℤ) ^ r - (p : ℤ) ^ r) * ((q : ℤ) ^ r + (p : ℤ) ^ (r + a)) := by
        have hcast : (((q ^ r - p ^ r) * (q ^ r + p ^ (r + a)) : ℕ) : ℤ) =
            ((q : ℤ) ^ r - (p : ℤ) ^ r) * ((q : ℤ) ^ r + (p : ℤ) ^ (r + a)) := by
          rw [Nat.cast_mul, Nat.cast_sub hpleq, Nat.cast_add]; push_cast; rfl
        rw [← hcast]; exact Int.natCast_dvd_natCast.mpr hD₂_dvd_B
      have hcongr_id : ((q : ℤ) ^ r - (p : ℤ) ^ r) * ((q : ℤ) ^ r + (p : ℤ) ^ (r + a)) -
          ((p : ℤ) ^ (2 * r + a) * (((p : ℤ) ^ (m - r) + 1) * ((p : ℤ) ^ (m - r - a) - 1))) =
          (D₂ : ℤ) * ((q : ℤ) ^ r - (p : ℤ) ^ m - (p : ℤ) ^ r + (p : ℤ) ^ (r + a)) := by
        have hD₂_cast : (D₂ : ℤ) = (p : ℤ) ^ m + (q : ℤ) ^ r := by dsimp only [D₂]; push_cast; rfl
        have h1 : (p : ℤ) ^ (2 * r + a) * (p : ℤ) ^ (m - r) * (p : ℤ) ^ (m - r - a) = (p : ℤ) ^ m * (p : ℤ) ^ m := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have h2 : (p : ℤ) ^ (2 * r + a) * (p : ℤ) ^ (m - r) = (p : ℤ) ^ m * (p : ℤ) ^ (r + a) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h3 : (p : ℤ) ^ (2 * r + a) * (p : ℤ) ^ (m - r - a) = (p : ℤ) ^ m * (p : ℤ) ^ r := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h4 : (p : ℤ) ^ (2 * r + a) = (p : ℤ) ^ r * (p : ℤ) ^ (r + a) := by
          rw [← pow_add]; congr 1; omega
        rw [hD₂_cast]
        linear_combination -h1 + h2 - h3 + h4
      have hD₂_dvd_rhs : (D₂ : ℤ) ∣ (p : ℤ) ^ (2 * r + a) *
          (((p : ℤ) ^ (m - r) + 1) * ((p : ℤ) ^ (m - r - a) - 1)) := by
        have h1 : (D₂ : ℤ) ∣ (D₂ : ℤ) * ((q : ℤ) ^ r - (p : ℤ) ^ m - (p : ℤ) ^ r + (p : ℤ) ^ (r + a)) :=
          dvd_mul_right _ _
        rw [← hcongr_id] at h1
        exact (dvd_sub_right hD₂_Z).mp h1
      have hD₂_nat : D₂ ∣ p ^ (2 * r + a) * ((p ^ (m - r) + 1) * (p ^ (m - r - a) - 1)) := by
        have hge1 : 1 ≤ p ^ (m - r - a) := Nat.one_le_pow _ _ (by omega)
        have hcast : ((p ^ (2 * r + a) * ((p ^ (m - r) + 1) * (p ^ (m - r - a) - 1)) : ℕ) : ℤ) =
            (p : ℤ) ^ (2 * r + a) * (((p : ℤ) ^ (m - r) + 1) * ((p : ℤ) ^ (m - r - a) - 1)) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hge1]; push_cast; rfl
        rw [← hcast] at hD₂_dvd_rhs
        exact Int.natCast_dvd_natCast.mp hD₂_dvd_rhs
      have hcop_p_D₂ : Nat.Coprime p D₂ := by
        apply Nat.coprime_of_dvd'
        intro t ht htp htD₂
        have htpm : t ∣ p ^ m := dvd_pow htp (by omega)
        have htqr : t ∣ q ^ r := (Nat.dvd_add_right htpm).mp htD₂
        have htq : t ∣ q := ht.dvd_of_dvd_pow htqr
        have h1 := Nat.dvd_gcd htp htq
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop_pq] at h1; exact h1
      have hD₂_dvd_small : D₂ ∣ (p ^ (m - r) + 1) * (p ^ (m - r - a) - 1) :=
        (hcop_p_D₂.symm.pow_right (2 * r + a)).dvd_of_dvd_mul_left hD₂_nat
      have hpos_small : 0 < (p ^ (m - r) + 1) * (p ^ (m - r - a) - 1) := by
        have : 2 ≤ p ^ (m - r - a) := by
          calc 2 ≤ p ^ 1 := by simp; omega
            _ ≤ p ^ (m - r - a) := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.mul_pos (by positivity) (by omega)
      have hle_D₂ := Nat.le_of_dvd hpos_small hD₂_dvd_small
      have hlt_D₂ : (p ^ (m - r) + 1) * (p ^ (m - r - a) - 1) < D₂ := by
        have h1 : p ^ (m - r - a) ≤ p ^ (m - r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : (p ^ (m - r) + 1) * (p ^ (m - r - a) - 1) ≤ (p ^ (m - r) + 1) * (p ^ (m - r - 1) - 1) :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h1 1)
        have h3 : (p ^ (m - r) + 1) * (p ^ (m - r - 1) - 1) < p ^ (2 * m - 2 * r - 1) := by
          have hpow : p ^ (m - r) * p ^ (m - r - 1) = p ^ (2 * m - 2 * r - 1) := by
            rw [← pow_add]; congr 1; omega
          have hge2 : p ^ (m - r - 1) < p ^ (m - r) :=
            Nat.pow_lt_pow_right (by omega) (by omega)
          have hge1 : 1 ≤ p ^ (m - r - 1) := Nat.one_le_pow _ _ (by omega)
          have hZ : (((p ^ (m - r) + 1) * (p ^ (m - r - 1) - 1) : ℕ) : ℤ) < ((p ^ (2 * m - 2 * r - 1) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hge1, Nat.cast_one]
            have hpowZ : ((p ^ (m - r) : ℕ) : ℤ) * ((p ^ (m - r - 1) : ℕ) : ℤ) = ((p ^ (2 * m - 2 * r - 1) : ℕ) : ℤ) := by
              exact_mod_cast hpow
            have hge2Z : ((p ^ (m - r - 1) : ℕ) : ℤ) < ((p ^ (m - r) : ℕ) : ℤ) := by exact_mod_cast hge2
            linarith
          exact_mod_cast hZ
        have h4 : p ^ (2 * m - 2 * r - 1) ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h5 : p ^ (m - 1) < D₂ := by
          have : p ^ (m - 1) ≤ p ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          have : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
          dsimp only [D₂]; omega
        omega
      omega
    · -- Case 2: m ≥ 2r + 1 ⟹ 0 < B₀ < D
      have hm_ge : 2 * r + 1 ≤ m := by omega
      have hqr_lt : q ^ r < p ^ (m - 1) := by
        calc q ^ r < (p ^ 2) ^ r := Nat.pow_lt_pow_left hqlt (by omega)
          _ = p ^ (2 * r) := by rw [← pow_mul]
          _ ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpra_le : p ^ (r + a) ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hquot_pos : 0 < (q ^ r - p ^ r) / (q - p) := by
        have hle : q - p ≤ q ^ r - p ^ r := Nat.le_of_dvd (by omega) hqp_dvd
        exact Nat.div_pos hle (by omega)
      have hB_pos : 0 < ((q ^ r - p ^ r) / (q - p)) * (q ^ r + p ^ (r + a)) :=
        Nat.mul_pos hquot_pos (by positivity)
      have hB_lt_D : ((q ^ r - p ^ r) / (q - p)) * (q ^ r + p ^ (r + a)) < p ^ (2 * m) - q ^ (2 * r) := by
        have hquot_lt : (q ^ r - p ^ r) / (q - p) < q ^ r := by
          have : (q ^ r - p ^ r) / (q - p) ≤ q ^ r - p ^ r := Nat.div_le_self _ _
          have : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
          omega
        have h1 : ((q ^ r - p ^ r) / (q - p)) * (q ^ r + p ^ (r + a)) < q ^ r * (p ^ (m - 1) + p ^ (m - 1)) := by
          have ha2 : q ^ r + p ^ (r + a) < p ^ (m - 1) + p ^ (m - 1) := by omega
          exact Nat.mul_lt_mul_of_lt_of_lt hquot_lt ha2
        have h2 : q ^ r * (p ^ (m - 1) + p ^ (m - 1)) < p ^ (m - 1) * (p ^ (m - 1) + p ^ (m - 1)) :=
          Nat.mul_lt_mul_of_pos_right hqr_lt (by positivity)
        have h3 : p ^ (m - 1) * (p ^ (m - 1) + p ^ (m - 1)) = 2 * p ^ (2 * m - 2) := by
          have : p ^ (m - 1) * p ^ (m - 1) = p ^ (2 * m - 2) := by rw [← pow_add]; congr 1; omega
          linarith
        have hq2r : q ^ (2 * r) < p ^ (2 * m - 2) := by
          have : q ^ (2 * r) = q ^ r * q ^ r := by rw [two_mul, pow_add]
          have : p ^ (2 * m - 2) = p ^ (m - 1) * p ^ (m - 1) := by rw [← pow_add]; congr 1; omega
          rw [‹q ^ (2 * r) = _›, ‹p ^ (2 * m - 2) = _›]
          exact Nat.mul_lt_mul_of_lt_of_lt hqr_lt hqr_lt
        have h4 : 3 * p ^ (2 * m - 2) < p ^ (2 * m) := by
          have hp2 : 4 ≤ p ^ 2 := by nlinarith
          have hpm : p ^ (2 * m) = p ^ 2 * p ^ (2 * m - 2) := by rw [← pow_add]; congr 1; omega
          have hpos : 0 < p ^ (2 * m - 2) := by positivity
          nlinarith
        omega
      exact absurd (Nat.le_of_dvd hB_pos hdvd) (by omega)
  -- Reduce s₀ ≠ s₁ to s₀ < s₁ by cyclic symmetry
  by_cases hlt : s₀ < s₁
  · exact hwlog s₀ s₁ hs₀ hlt hsum
  · intro hdvd
    have hgt : s₁ < s₀ := by omega
    set D : ℕ := p ^ (2 * m) - q ^ (2 * r)
    set Q : ℕ := (q ^ r - p ^ r) / (q - p)
    have hsym : D ∣ q ^ r * (Q * (q ^ r + p ^ (r + s₁))) := by
      have hid : p ^ (r + s₁) * (Q * (q ^ r + p ^ (r + s₀))) =
          q ^ r * (Q * (q ^ r + p ^ (r + s₁))) + Q * D := by
        have h2m : p ^ (r + s₁) * p ^ (r + s₀) = p ^ (2 * m) := by
          rw [← pow_add]; congr 1; omega
        have hq2r : q ^ r * q ^ r = q ^ (2 * r) := by rw [← pow_add]; congr 1; omega
        have hZ : ((p ^ (r + s₁) * (Q * (q ^ r + p ^ (r + s₀))) : ℕ) : ℤ) =
            ((q ^ r * (Q * (q ^ r + p ^ (r + s₁))) + Q * D : ℕ) : ℤ) := by
          dsimp only [D]
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_add, Nat.cast_add, Nat.cast_sub (le_of_lt hpk)]
          have h2mZ : ((p ^ (r + s₁) : ℕ) : ℤ) * ((p ^ (r + s₀) : ℕ) : ℤ) = ((p ^ (2 * m) : ℕ) : ℤ) := by
            exact_mod_cast h2m
          have hq2rZ : ((q ^ r : ℕ) : ℤ) * ((q ^ r : ℕ) : ℤ) = ((q ^ (2 * r) : ℕ) : ℤ) := by
            exact_mod_cast hq2r
          linear_combination (Q : ℤ) * (h2mZ - hq2rZ)
        exact_mod_cast hZ
      have h1 : D ∣ p ^ (r + s₁) * (Q * (q ^ r + p ^ (r + s₀))) := dvd_mul_of_dvd_right hdvd _
      rw [hid] at h1
      exact (Nat.dvd_add_left (dvd_mul_left D _)).mp h1
    have hcop_q_D : Nat.Coprime q D := by
      apply Nat.coprime_of_dvd'
      intro t ht htq htD
      have htq2r : t ∣ q ^ (2 * r) := dvd_pow htq (by omega)
      have htp2m : t ∣ p ^ (2 * m) := by
        have hadd : D + q ^ (2 * r) = p ^ (2 * m) := Nat.sub_add_cancel (le_of_lt hpk)
        exact hadd ▸ dvd_add htD htq2r
      have htp : t ∣ p := ht.dvd_of_dvd_pow htp2m
      have h1 := Nat.dvd_gcd htp htq
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop_pq] at h1; exact h1
    have hdvd' : D ∣ Q * (q ^ r + p ^ (r + s₁)) :=
      (hcop_q_D.symm.pow_right r).dvd_of_dvd_mul_left hsym
    exact hwlog s₁ s₀ hs₁ hgt (by omega) hdvd'

/-- **Unconditional Exponential Lower Bound on the Minimum Element of Equal-Valley 2-Circuits:** -/
theorem collatz_equal_valley_two_circuit_exp_xmin_lower_bound
    (r k s₀ s₁ x₀ : ℕ) (hr : 1 ≤ r) (hs₀ : 1 ≤ s₀) (hs : s₀ < s₁)
    (hsum : 2 * r + s₀ + s₁ = k) (hpk : 3 ^ (2 * r) < 2 ^ k)
    (hcyc : (2 ^ k - 3 ^ (2 * r)) * x₀ = (3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀))) :
    (16 ^ r < 3 * 9 ^ r * x₀) ∧ (s₁ = s₀ + 1 → 4 ^ r < 6 * x₀) := by
  set D : ℕ := 2 ^ k - 3 ^ (2 * r)
  have hD_pos : 0 < D := Nat.sub_pos_of_lt hpk
  have hdvd : D ∣ (3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀)) := ⟨x₀, hcyc.symm⟩
  -- By Theorem 49, 2^k < 2 * 3^(2r) = 2 * 9^r
  have h9r : 3 ^ (2 * r) = 9 ^ r := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
  have h2k_lt : 2 ^ k < 2 * 9 ^ r := by
    by_contra hge; push Not at hge
    rw [← h9r] at hge
    exact collatz_no_nonminimal_k_equal_valley_two_circuit r k s₀ s₁ hr hge hs₀ (by omega) (by omega) hsum hdvd
  -- By Theorem 44 Part 2, D ≤ (2^(s₁ - s₀) - 1) * (2^(s₀ + s₁) - 1)
  have hD_le := (collatz_equal_valley_two_circuit_divisibility 2 3 r s₀ s₁
    le_rfl (by omega) (by decide) hr hs₀ (le_of_lt hs) (by rw [hsum]; exact hpk)).2
    rfl rfl hs (by rw [hsum]; exact hdvd)
  rw [hsum] at hD_le
  -- Elementary bound: 3 * (3^r - 2^r) ≥ 3^r, so 3 * B₀ > 9^r
  have h3_diff : 3 ^ r ≤ 3 * (3 ^ r - 2 ^ r) := by
    have h2le : 2 ^ r ≤ 2 * 3 ^ (r - 1) := by
      have hind : ∀ n : ℕ, 1 ≤ n → 2 ^ n ≤ 2 * 3 ^ (n - 1) := by
        intro n hn; induction n with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => norm_num
          | succ u =>
            have h1 := ih (by omega)
            simp only [Nat.add_sub_cancel] at h1 ⊢
            rw [pow_succ, pow_succ]; omega
      exact hind r hr
    have h3eq : 3 ^ r = 3 * 3 ^ (r - 1) := by rw [← pow_succ', show r - 1 + 1 = r by omega]
    omega
  have h3B_gt : 9 ^ r < 3 * ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀))) := by
    have hpos : 0 < 2 ^ (r + s₀) := by positivity
    have h9 : 9 ^ r = 3 ^ r * 3 ^ r := by rw [← h9r, two_mul, pow_add]
    have h1 : 3 ^ r * 3 ^ r < 3 ^ r * (3 ^ r + 2 ^ (r + s₀)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have h2 : 3 ^ r * (3 ^ r + 2 ^ (r + s₀)) ≤ (3 * (3 ^ r - 2 ^ r)) * (3 ^ r + 2 ^ (r + s₀)) :=
      Nat.mul_le_mul_right _ h3_diff
    linarith
  constructor
  · -- Part 1: 16^r < 3 * 9^r * x₀
    have hD16 : D * 16 ^ r < 9 ^ r * 9 ^ r := by
      have h1 : D < 2 ^ (2 * s₁) := by
        have ha : 2 ^ (s₁ - s₀) - 1 < 2 ^ (s₁ - s₀) := by
          have : 1 ≤ 2 ^ (s₁ - s₀) := Nat.one_le_pow _ _ (by omega); omega
        have hb : 2 ^ (s₀ + s₁) - 1 < 2 ^ (s₀ + s₁) := by
          have : 1 ≤ 2 ^ (s₀ + s₁) := Nat.one_le_pow _ _ (by omega); omega
        have hc : (2 ^ (s₁ - s₀) - 1) * (2 ^ (s₀ + s₁) - 1) < 2 ^ (s₁ - s₀) * 2 ^ (s₀ + s₁) :=
          Nat.mul_lt_mul_of_lt_of_lt ha hb
        have hd : 2 ^ (s₁ - s₀) * 2 ^ (s₀ + s₁) = 2 ^ (2 * s₁) := by rw [← pow_add]; congr 1; omega
        omega
      have h2 : 4 * (2 ^ (2 * s₁) * 16 ^ r) ≤ 2 ^ (2 * k) := by
        have h16 : 16 ^ r = 2 ^ (4 * r) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        rw [h16, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (2 * k) < 4 * (9 ^ r * 9 ^ r) := by
        have : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
        rw [this]
        have := Nat.mul_lt_mul_of_lt_of_lt h2k_lt h2k_lt
        linarith
      have h4 : D * 16 ^ r < 2 ^ (2 * s₁) * 16 ^ r := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      omega
    have hmul : D * 16 ^ r < D * (3 * 9 ^ r * x₀) := by
      have h1 : D * (3 * 9 ^ r * x₀) = 9 ^ r * (3 * (D * x₀)) := by ring
      rw [h1, hcyc]
      have h2 : 9 ^ r * 9 ^ r < 9 ^ r * (3 * ((3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + s₀)))) :=
        Nat.mul_lt_mul_of_pos_left h3B_gt (by positivity)
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  · -- Part 2: s₁ = s₀ + 1 ⟹ 4^r < 6 * x₀
    intro hbal
    have hD4 : D * 4 ^ r < 2 * 9 ^ r := by
      have h1 : s₁ - s₀ = 1 := by omega
      rw [h1] at hD_le
      have hD_lt : D < 2 ^ (s₀ + s₁) := by
        have : 1 ≤ 2 ^ (s₀ + s₁) := Nat.one_le_pow _ _ (by omega)
        norm_num at hD_le; omega
      have h4r : 4 ^ r = 2 ^ (2 * r) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      have h2 : D * 4 ^ r < 2 ^ (s₀ + s₁) * 2 ^ (2 * r) := by
        rw [h4r]; exact Nat.mul_lt_mul_of_pos_right hD_lt (by positivity)
      have h3 : 2 ^ (s₀ + s₁) * 2 ^ (2 * r) = 2 ^ k := by rw [← pow_add]; congr 1; omega
      omega
    have hmul : D * 4 ^ r < D * (6 * x₀) := by
      have h1 : D * (6 * x₀) = 2 * (3 * (D * x₀)) := by ring
      rw [h1, hcyc]
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul


/-- Helper: `(companionRad o p) ^ o = p • 1` for `1 ≤ o`. -/
private lemma companionRad_pow_self {o : ℕ} (ho : 1 ≤ o) (p : ℤ) :
    (companionRad o p) ^ o = p • (1 : Matrix (Fin o) (Fin o) ℤ) := by
  have hpow : (companionRad o p) ^ o = (companionRad o p) * (companionRad o p) ^ (o - 1) := by
    conv_lhs => arg 2; rw [show o = (o - 1) + 1 by omega]
    exact pow_succ' _ _
  rw [hpow]
  ext i l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hi : i.val + 1 < o
  · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin o)]
    · simp only [companionRad, ↓reduceIte, one_mul]
      rw [companionRad_pow_apply ho p (o - 1) (by omega) ⟨i.val + 1, hi⟩ l]
      have h1 : ¬ (i.val + 1 + (o - 1) = l.val) := by omega
      have h2 : (i.val + 1 + (o - 1) = l.val + o) ↔ (i = l) := by
        constructor
        · intro h; exact Fin.ext (by omega)
        · intro h; subst h; omega
      simp only [h1, h2, ↓reduceIte]
      split_ifs <;> simp
    · intro r _ hr
      have hne1 : ¬ (i.val + 1 = r.val) := fun h => hr (Fin.ext h.symm)
      have hne2 : ¬ (i.val + 1 = o ∧ r.val = 0) := fun h => by omega
      simp only [companionRad, hne1, hne2, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hieq : i.val + 1 = o := by omega
    rw [Finset.sum_eq_single (⟨0, ho⟩ : Fin o)]
    · simp only [companionRad, hieq, show ¬ (o = 0) by omega, and_self, ↓reduceIte]
      rw [companionRad_pow_apply ho p (o - 1) (by omega) ⟨0, ho⟩ l]
      have h1 : (0 + (o - 1) = l.val) ↔ (i = l) := by
        constructor
        · intro h; exact Fin.ext (by omega)
        · intro h; subst h; omega
      have h2 : ¬ (0 + (o - 1) = l.val + o) := by omega
      simp only [h1, h2, ↓reduceIte]
    · intro r _ hr
      have hne1 : ¬ (i.val + 1 = r.val) := by omega
      have hne2 : ¬ (i.val + 1 = o ∧ r.val = 0) := fun h => hr (Fin.ext h.2)
      simp only [companionRad, hne1, hne2, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Negative-Defect (`21 → 12`) Linear-Fraction `Ω(o)`-Swap Exclusion for `3x + 1`:** -/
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
  have ho1 : 1 ≤ o := by omega
  set C : Matrix (Fin o) (Fin o) ℤ := companionRad o 2
  set A : Matrix (Fin o) (Fin o) ℤ := 1 - C ^ (d + 1 - c) + C ^ (o - c)
  let coef : Fin o → ℤ := fun j =>
    if j.val = 0 then 1
    else if j.val = d + 1 - c then -1
    else if j.val = o - c then 1
    else 0
  let j0 : Fin o := ⟨0, ho1⟩
  let j1 : Fin o := ⟨d + 1 - c, by omega⟩
  let j2 : Fin o := ⟨o - c, by omega⟩
  have hd01 : j0 ≠ j1 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j1] at this; omega
  have hd02 : j0 ≠ j2 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j2] at this; omega
  have hd12 : j1 ≠ j2 := fun h => by have := congr_arg Fin.val h; dsimp [j1, j2] at this; omega
  have hsum_c : ∑ j : Fin o, coef j • C ^ j.val = A := by
    have hsub : ({j0, j1, j2} : Finset (Fin o)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hne0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hne1 : j.val ≠ d + 1 - c := fun h => hj.2.1 (Fin.ext h)
      have hne2 : j.val ≠ o - c := fun h => hj.2.2 (Fin.ext h)
      simp only [coef, hne0, hne1, hne2, ↓reduceIte, zero_smul])]
    rw [Finset.sum_insert (by simp [hd01, hd02]), Finset.sum_insert (by simp [hd12]), Finset.sum_singleton]
    have hc0 : coef j0 = 1 := by simp [coef, j0]
    have hc1' : coef j1 = -1 := by simp [coef, j1, show d + 1 - c ≠ 0 by omega]
    have hc2' : coef j2 = 1 := by simp [coef, j2, show o - c ≠ 0 by omega, show o - c ≠ d + 1 - c by omega]
    rw [hc0, hc1', hc2']
    simp only [j0, j1, j2, pow_zero, one_smul, neg_smul, A]
    abel
  -- Part 1: Mod-2 nonvanishing via Theorem 47
  have hdet_ne : A.det ≠ 0 := by
    rw [← hsum_c]
    exact collatz_mod2_defect_det_nonvanishing ho1 coef (by simp [coef])
  -- Equilibrated Hadamard bound via Theorem 46
  have hhad : |(A.det : ℝ)| ^ 2 ≤ (1 + 2 * (2 : ℝ) ^ ((2 * ((o - c : ℕ) : ℝ)) / (o : ℝ))) ^ o := by
    have hH := collatz_companion_circulant_equilibrated_hadamard ho1 2 (by omega) coef
    change |((∑ j : Fin o, coef j • C ^ j.val).det : ℝ)| ^ 2 ≤ _ at hH
    rw [hsum_c] at hH
    have hsum_le : ∑ j : Fin o, (coef j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ)) ≤
        1 + 2 * (2 : ℝ) ^ ((2 * ((o - c : ℕ) : ℝ)) / (o : ℝ)) := by
      have hsub : ({j0, j1, j2} : Finset (Fin o)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun j _ hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
        have hne1 : j.val ≠ d + 1 - c := fun h => hj.2.1 (Fin.ext h)
        have hne2 : j.val ≠ o - c := fun h => hj.2.2 (Fin.ext h)
        simp only [coef, hne0, hne1, hne2, ↓reduceIte, Int.cast_zero, zero_pow (by omega : 2 ≠ 0), zero_mul])]
      rw [Finset.sum_insert (by simp [hd01, hd02]), Finset.sum_insert (by simp [hd12]), Finset.sum_singleton]
      have hsq0 : (coef j0 : ℝ) ^ 2 = 1 := by simp [coef, j0]
      have hsq1 : (coef j1 : ℝ) ^ 2 = 1 := by simp [coef, j1, show d + 1 - c ≠ 0 by omega]
      have hsq2 : (coef j2 : ℝ) ^ 2 = 1 := by simp [coef, j2, show o - c ≠ 0 by omega, show o - c ≠ d + 1 - c by omega]
      rw [hsq0, hsq1, hsq2]
      simp only [one_mul, Nat.cast_ofNat, j0, j1, j2, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero]
      have ho_pos : (0 : ℝ) < (o : ℝ) := by exact_mod_cast ho1
      have hle_exp : (2 : ℝ) ^ ((2 * ((d + 1 - c : ℕ) : ℝ)) / (o : ℝ)) ≤
          (2 : ℝ) ^ ((2 * ((o - c : ℕ) : ℝ)) / (o : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply div_le_div_of_nonneg_right _ (le_of_lt ho_pos)
        have : ((d + 1 - c : ℕ) : ℝ) ≤ ((o - c : ℕ) : ℝ) := by exact_mod_cast (by omega : d + 1 - c ≤ o - c)
        linarith
      linarith
    have hsum_nn : 0 ≤ ∑ j : Fin o, (coef j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ)) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
    exact le_trans hH (pow_le_pow_left₀ hsum_nn hsum_le o)
  -- Part 2: Multiply numerator by 2 to turn negative defect into complementary nonnegative defect!
  have hpart2 : (2 ^ k - 3 ^ o) ∣
      (∑ r : Fin o, 3 ^ (o - 1 - r.val) *
        2 ^ ((r.val * k) / o - if c ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ d then 1 else 0)) →
      ((2 ^ k - 3 ^ o : ℕ) : ℝ) ^ 2 ≤
        (1 + 2 * (2 : ℝ) ^ ((2 * ((o - c : ℕ) : ℝ)) / (o : ℝ))) ^ o := by
    intro hdvd
    have ho_lt_k : o < k := by
      by_contra hle; push Not at hle
      have : 2 ^ k ≤ 2 ^ o := Nat.pow_le_pow_right (by omega) hle
      have : 2 ^ o < 3 ^ o := Nat.pow_lt_pow_left (by omega : 2 < 3) (by omega)
      omega
    let δ : Fin o → ℕ := fun r =>
      if c ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ d then 0 else 1
    have hmul2 : 2 * (∑ r : Fin o, 3 ^ (o - 1 - r.val) *
        2 ^ ((r.val * k) / o - if c ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ d then 1 else 0)) =
        ∑ r : Fin o, 3 ^ (o - 1 - r.val) * 2 ^ ((r.val * k) / o + δ r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      dsimp only [δ]
      by_cases hcd_r : c ≤ o - 1 - (r.val * k) % o ∧ o - 1 - (r.val * k) % o ≤ d
      · have hr_pos : 1 ≤ r.val := by
          by_contra hr0
          have hr_eq : r.val = 0 := by omega
          rw [hr_eq, zero_mul, Nat.zero_mod, Nat.sub_zero] at hcd_r
          omega
        have hdiv_pos : 1 ≤ (r.val * k) / o := by
          have : o ≤ r.val * k := by
            calc o ≤ 1 * k := by omega
              _ ≤ r.val * k := Nat.mul_le_mul_right k hr_pos
          exact Nat.div_pos this (by omega)
        simp only [hcd_r, and_self, ↓reduceIte, add_zero]
        have h2pow : 2 * 2 ^ ((r.val * k) / o - 1) = 2 ^ ((r.val * k) / o) := by
          rw [← pow_succ', Nat.sub_add_cancel hdiv_pos]
        calc 2 * (3 ^ (o - 1 - r.val) * 2 ^ ((r.val * k) / o - 1))
            = 3 ^ (o - 1 - r.val) * (2 * 2 ^ ((r.val * k) / o - 1)) := by ring
          _ = 3 ^ (o - 1 - r.val) * 2 ^ ((r.val * k) / o) := by rw [h2pow]
      · simp only [hcd_r, ↓reduceIte, Nat.sub_zero]
        have h2pow : 2 * 2 ^ ((r.val * k) / o) = 2 ^ ((r.val * k) / o + 1) := by rw [pow_succ']
        calc 2 * (3 ^ (o - 1 - r.val) * 2 ^ ((r.val * k) / o))
            = 3 ^ (o - 1 - r.val) * (2 * 2 ^ ((r.val * k) / o)) := by ring
          _ = 3 ^ (o - 1 - r.val) * 2 ^ ((r.val * k) / o + 1) := by rw [h2pow]
    have hdvd2 : (2 ^ k - 3 ^ o) ∣ ∑ r : Fin o, 3 ^ (o - 1 - r.val) * 2 ^ ((r.val * k) / o + δ r) := by
      rw [← hmul2]; exact dvd_mul_of_dvd_right hdvd 2
    have hdvd_det := collatz_companion_defect_det_dvd ho1 2 3 k le_rfl (by omega) (by decide) hk hcop_ok hpk δ
    rw [Nat.gcd_eq_left hdvd2] at hdvd_det
    have hbij : Function.Bijective (fun r : Fin o => (⟨o - 1 - (r.val * k) % o, by omega⟩ : Fin o)) := by
      apply Finite.injective_iff_bijective.mp
      intro r₁ r₂ h
      have hv : o - 1 - (r₁.val * k) % o = o - 1 - (r₂.val * k) % o := congr_arg Fin.val h
      have hlt1 : (r₁.val * k) % o < o := Nat.mod_lt _ (by omega)
      have hlt2 : (r₂.val * k) % o < o := Nat.mod_lt _ (by omega)
      have hmod : (r₁.val * k) % o = (r₂.val * k) % o := by omega
      have hcancel : r₁.val ≡ r₂.val [MOD o] := Nat.ModEq.cancel_right_of_coprime hcop_ok hmod
      exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hcancel; exact hcancel)
    let e : Fin o ≃ Fin o := Equiv.ofBijective _ hbij
    -- Matrix equals C^c * A!
    have hmat_eq : (((2 : ℤ) - 1) • (1 : Matrix (Fin o) (Fin o) ℤ) +
        (C - 1) * ∑ r : Fin o, ((2 : ℤ) ^ (δ r) - 1) • C ^ (o - 1 - (r.val * k) % o)) = C ^ c * A := by
      have hsum_e : ∑ r : Fin o, ((2 : ℤ) ^ (δ r) - 1) • C ^ (o - 1 - (r.val * k) % o) =
          ∑ j : Fin o, (if c ≤ j.val ∧ j.val ≤ d then 0 else C ^ j.val) := by
        have h1 : ∀ r : Fin o, ((2 : ℤ) ^ (δ r) - 1) • C ^ (o - 1 - (r.val * k) % o) =
            if c ≤ (e r).val ∧ (e r).val ≤ d then 0 else C ^ (e r).val := by
          intro r
          have hev : (e r).val = o - 1 - (r.val * k) % o := rfl
          rw [hev]; dsimp only [δ]; split_ifs <;> simp
        simp_rw [h1]
        exact Equiv.sum_comp e (fun j : Fin o => if c ≤ j.val ∧ j.val ≤ d then 0 else C ^ j.val)
      have hsum_split : (∑ j : Fin o, (if c ≤ j.val ∧ j.val ≤ d then 0 else C ^ j.val)) +
          (∑ j : Fin o, (if c ≤ j.val ∧ j.val ≤ d then C ^ j.val else 0)) = ∑ j : Fin o, C ^ j.val := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
      have hsum_all : (C - 1) * ∑ j : Fin o, C ^ j.val = C ^ o - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => C ^ j) o, Finset.mul_sum]
        have hterm : ∀ t : ℕ, (C - 1) * C ^ t = C ^ (t + 1) - C ^ t := by
          intro t; rw [sub_mul, one_mul, pow_succ']
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun t => C ^ t) o, pow_zero]
      have hsum_blk : (C - 1) * ∑ j : Fin o, (if c ≤ j.val ∧ j.val ≤ d then C ^ j.val else 0) = C ^ (d + 1) - C ^ c := by
        have hsr : ∑ j : Fin o, (if c ≤ j.val ∧ j.val ≤ d then C ^ j.val else 0) =
            ∑ t ∈ Finset.range (d + 1 - c), C ^ (c + t) := by
          rw [Fin.sum_univ_eq_sum_range (fun j => if c ≤ j ∧ j ≤ d then C ^ j else 0) o]
          have hsplit : Finset.range o = Finset.range (c + (d + 1 - c) + (o - d - 1)) := by congr 1; omega
          rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
          have hz1 : ∑ x ∈ Finset.range c, (if c ≤ x ∧ x ≤ d then C ^ x else 0) = 0 :=
            Finset.sum_eq_zero (fun x hx => by have := Finset.mem_range.mp hx; simp only [show ¬ (c ≤ x ∧ x ≤ d) by omega, ↓reduceIte])
          have hz3 : ∑ x ∈ Finset.range (o - d - 1), (if c ≤ c + (d + 1 - c) + x ∧ c + (d + 1 - c) + x ≤ d then C ^ (c + (d + 1 - c) + x) else 0) = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp only [show ¬ (c ≤ c + (d + 1 - c) + x ∧ c + (d + 1 - c) + x ≤ d) by omega, ↓reduceIte])
          have hmid : ∑ t ∈ Finset.range (d + 1 - c), (if c ≤ c + t ∧ c + t ≤ d then C ^ (c + t) else 0) =
              ∑ t ∈ Finset.range (d + 1 - c), C ^ (c + t) :=
            Finset.sum_congr rfl (fun t ht => by
              have := Finset.mem_range.mp ht
              simp only [show c ≤ c + t by omega, show c + t ≤ d by omega, and_self, ↓reduceIte])
          rw [hz1, hz3, hmid, zero_add, add_zero]
        rw [hsr, Finset.mul_sum]
        have hterm : ∀ t : ℕ, (C - 1) * C ^ (c + t) = C ^ (c + (t + 1)) - C ^ (c + t) := by
          intro t; rw [sub_mul, one_mul, show c + (t + 1) = (c + t) + 1 by omega, pow_succ']
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun t => C ^ (c + t)) (d + 1 - c), add_zero,
            show c + (d + 1 - c) = d + 1 by omega]
      have hmul_comp : (C - 1) * ∑ j : Fin o, (if c ≤ j.val ∧ j.val ≤ d then 0 else C ^ j.val) =
          (C ^ o - 1) - (C ^ (d + 1) - C ^ c) := by
        have hadd := congr_arg (fun M => (C - 1) * M) hsum_split
        rw [mul_add, hsum_all, hsum_blk] at hadd
        exact eq_sub_of_add_eq hadd
      rw [hsum_e, hmul_comp, show (2 : ℤ) - 1 = 1 by norm_num, one_smul]
      dsimp only [A]
      rw [mul_add, mul_sub, mul_one, ← pow_add, ← pow_add,
          show c + (d + 1 - c) = d + 1 by omega, show c + (o - c) = o by omega]
      abel
    simp only [Nat.cast_ofNat] at hdvd_det
    rw [hmat_eq, Matrix.det_mul] at hdvd_det
    -- Cancel (C ^ c).det since ((C ^ c).det)^o = 2^(o * c) and 2^k - 3^o is odd!
    have hCc_dvd_2 : (C ^ c).det ∣ (2 : ℤ) ^ (o * c) := by
      have hpow : ((C ^ c).det) ^ o = (2 : ℤ) ^ (o * c) := by
        rw [← Matrix.det_pow, ← pow_mul, mul_comm c o, pow_mul, Matrix.det_pow,
            companionRad_pow_self ho1 2, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
            mul_one, ← pow_mul]
      exact ⟨((C ^ c).det) ^ (o - 1), by rw [← pow_succ', show o - 1 + 1 = o by omega, hpow]⟩
    have hcop_2_D : Nat.Coprime (2 ^ k - 3 ^ o) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h2D
      have h2_2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      have h2_3o : 2 ∣ 3 ^ o := by
        have hadd : (2 ^ k - 3 ^ o) + 3 ^ o = 2 ^ k := Nat.sub_add_cancel (le_of_lt hpk)
        rw [← hadd] at h2_2k
        exact (Nat.dvd_add_right h2D).mp h2_2k
      have h2_3 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2_3o
      omega
    have hcop_Cc : IsCoprime ((2 ^ k - 3 ^ o : ℕ) : ℤ) (C ^ c).det := by
      have hcop_pow : IsCoprime ((2 ^ k - 3 ^ o : ℕ) : ℤ) ((2 ^ (o * c) : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (hcop_2_D.pow_right (o * c))
      have hcast : ((2 ^ (o * c) : ℕ) : ℤ) = (2 : ℤ) ^ (o * c) := by push_cast; rfl
      rw [hcast] at hcop_pow
      obtain ⟨q', hq'⟩ := hCc_dvd_2
      rw [hq'] at hcop_pow
      exact hcop_pow.of_mul_right_left
    have hdvd_A : ((2 ^ k - 3 ^ o : ℕ) : ℤ) ∣ A.det := hcop_Cc.dvd_of_dvd_mul_left hdvd_det
    have hle_abs : ((2 ^ k - 3 ^ o : ℕ) : ℝ) ≤ |(A.det : ℝ)| := by
      have h1 : (2 ^ k - 3 ^ o : ℕ) ≤ Int.natAbs A.det :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) (Int.natCast_dvd.mp hdvd_A)
      have h2 : ((2 ^ k - 3 ^ o : ℕ) : ℝ) ≤ ((Int.natAbs A.det : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((Int.natAbs A.det : ℕ) : ℝ) = |(A.det : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [← h3]; exact h2
    exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hle_abs 2) hhad
  refine ⟨hdet_ne, hpart2, ?_⟩
  -- Part 3: Unconditional exclusion when 2 * 3^o ≤ 2^k and k - o ≤ c (so o - c ≤ 2*o - k)
  intro hnonmin hc_ge hdvd
  have hbound := hpart2 hdvd
  have hD_ge : (3 : ℝ) ^ o ≤ ((2 ^ k - 3 ^ o : ℕ) : ℝ) := by
    have : 3 ^ o ≤ 2 ^ k - 3 ^ o := by omega
    exact_mod_cast this
  have hD_sq_ge : (9 : ℝ) ^ o ≤ ((2 ^ k - 3 ^ o : ℕ) : ℝ) ^ 2 := by
    calc (9 : ℝ) ^ o = ((3 : ℝ) ^ o) ^ 2 := by
          rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      _ ≤ ((2 ^ k - 3 ^ o : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hD_ge 2
  have hrpow_lt : (2 : ℝ) ^ ((2 * ((o - c : ℕ) : ℝ)) / (o : ℝ)) < 16 / 9 := by
    have ho_pos : (0 : ℝ) < (o : ℝ) := by exact_mod_cast ho1
    have hpow_lt : ((2 : ℝ) ^ ((2 * ((o - c : ℕ) : ℝ)) / (o : ℝ))) ^ o < (16 / 9 : ℝ) ^ o := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          div_mul_cancel₀ _ (ne_of_gt ho_pos),
          show (2 : ℝ) * ((o - c : ℕ) : ℝ) = ((2 * (o - c) : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have h2k_ge : (2 : ℝ) * (3 : ℝ) ^ o ≤ (2 : ℝ) ^ k := by exact_mod_cast hnonmin
      have h2_2k_ge : 4 * (9 : ℝ) ^ o ≤ (2 : ℝ) ^ (2 * k) := by
        have h1 : ((2 : ℝ) * (3 : ℝ) ^ o) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2k_ge 2
        calc 4 * (9 : ℝ) ^ o = ((2 : ℝ) * (3 : ℝ) ^ o) ^ 2 := by
              rw [mul_pow, show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 o, pow_mul]; norm_num
          _ ≤ ((2 : ℝ) ^ k) ^ 2 := h1
          _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have h2_oc : (2 : ℝ) ^ (2 * (o - c)) * (2 : ℝ) ^ (2 * k) ≤ (16 : ℝ) ^ o := by
        rw [← pow_add]
        calc (2 : ℝ) ^ (2 * (o - c) + 2 * k)
            ≤ (2 : ℝ) ^ (4 * o) := by
              apply pow_le_pow_right₀ (by norm_num); omega
          _ = (16 : ℝ) ^ o := by rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
      rw [div_pow, lt_div_iff₀ (by positivity)]
      have hpos9 : (0 : ℝ) < (9 : ℝ) ^ o := by positivity
      have h2_oc_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (o - c)) := by positivity
      nlinarith
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge o
    linarith
  have hbase_lt : 1 + 2 * (2 : ℝ) ^ ((2 * ((o - c : ℕ) : ℝ)) / (o : ℝ)) < 9 := by linarith
  have hpow_lt9 : (1 + 2 * (2 : ℝ) ^ ((2 * ((o - c : ℕ) : ℝ)) / (o : ℝ))) ^ o < (9 : ℝ) ^ o :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
  linarith

/-- **Universal `B`-Block `(2, q)`-Collatz `Ω(o)`-Swap Exclusion (ALL Odd `q ≥ 3`, ALL `B ≥ 1`, Pure-`ℕ` Condition):** -/
theorem collatz_universal_b_block_linear_swap_exclusion
    {o : ℕ} (ho : 2 ≤ o) (q k b_max B : ℕ) (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hk : 1 ≤ k) (hcop_ok : Nat.Coprime o k) (hnonmin : 2 * q ^ o ≤ 2 ^ k)
    (_hbmax : b_max + 1 < o) (hB : 1 ≤ B)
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
  intro hdvd
  have ho1 : 1 ≤ o := by omega
  have hpk : q ^ o < 2 ^ k := by
    have : 1 ≤ q ^ o := Nat.one_le_pow _ _ (by omega); omega
  have hcop_2q : Nat.Coprime 2 q := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  set A : Matrix (Fin o) (Fin o) ℤ := ∑ j : Fin o, c j • (companionRad o 2) ^ j.val
  -- 1. Nonvanishing from Theorem 47
  have hdet_ne : A.det ≠ 0 :=
    collatz_mod2_defect_det_nonvanishing ho1 c (by rw [hc0]; decide)
  -- 2. Divisibility (2^k - q^o) ∣ A.det from Theorem 39
  let δ : Fin o → ℕ := fun r =>
    if S ⟨o - 1 - (r.val * k) % o,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) ho) Nat.zero_lt_one)⟩ then 1 else 0
  have hdvd_det := collatz_companion_defect_det_dvd ho1 2 q k le_rfl (by omega) hcop_2q hk hcop_ok hpk δ
  rw [Nat.gcd_eq_left hdvd] at hdvd_det
  have hbij : Function.Bijective (fun r : Fin o =>
      (⟨o - 1 - (r.val * k) % o,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) ho) Nat.zero_lt_one)⟩ : Fin o)) := by
    apply Finite.injective_iff_bijective.mp
    intro r₁ r₂ h
    have hv : o - 1 - (r₁.val * k) % o = o - 1 - (r₂.val * k) % o := congr_arg Fin.val h
    have hlt1 : (r₁.val * k) % o < o := Nat.mod_lt _ (by omega)
    have hlt2 : (r₂.val * k) % o < o := Nat.mod_lt _ (by omega)
    have hmod : (r₁.val * k) % o = (r₂.val * k) % o := by omega
    have hcancel : r₁.val ≡ r₂.val [MOD o] := Nat.ModEq.cancel_right_of_coprime hcop_ok hmod
    exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hcancel; exact hcancel)
  let e : Fin o ≃ Fin o := Equiv.ofBijective _ hbij
  have hsum_e : ∑ r : Fin o, ((2 : ℤ) ^ (δ r) - 1) • (companionRad o 2) ^ (o - 1 - (r.val * k) % o) =
      ∑ j : Fin o, (if S j then (1 : ℤ) else 0) • (companionRad o 2) ^ j.val := by
    have h1 : ∀ r : Fin o, ((2 : ℤ) ^ (δ r) - 1) • (companionRad o 2) ^ (o - 1 - (r.val * k) % o) =
        (if S (e r) then (1 : ℤ) else 0) • (companionRad o 2) ^ (e r).val := by
      intro r
      have her : e r = ⟨o - 1 - (r.val * k) % o,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) ho) Nat.zero_lt_one)⟩ := rfl
      rw [her]; dsimp only [δ]; split_ifs <;> simp
    simp_rw [h1]
    exact Equiv.sum_comp e (fun j : Fin o => (if S j then (1 : ℤ) else 0) • (companionRad o 2) ^ j.val)
  simp only [Nat.cast_ofNat] at hdvd_det
  rw [hsum_e, show (2 : ℤ) - 1 = 1 by norm_num, one_smul, hmat] at hdvd_det
  -- 3. Equilibrated Hadamard bound from Theorem 46: |det A|^2 ≤ (1 + 2*B * 2^(2*(b_max+1)/o))^o
  have hhad := collatz_companion_circulant_equilibrated_hadamard ho1 2 (by omega) c
  change |(A.det : ℝ)| ^ 2 ≤ _ at hhad
  have ho_pos : (0 : ℝ) < (o : ℝ) := by exact_mod_cast ho1
  set R : ℝ := (2 : ℝ) ^ ((2 * ((b_max + 1 : ℕ) : ℝ)) / (o : ℝ))
  have hsum_le : ∑ j : Fin o, (c j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ)) ≤
      1 + (2 * B : ℕ) * R := by
    let j0 : Fin o := ⟨0, Nat.lt_of_lt_of_le (by decide) ho⟩
    let F : Finset (Fin o) := Finset.univ.filter (fun j : Fin o => 0 < j.val ∧ c j ≠ 0)
    have hsub : insert j0 F ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun j _ hj => by
      simp only [F, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      have hj0 : 0 < j.val := by
        by_contra h0; exact hj.1 (Fin.ext (by dsimp [j0]; omega))
      have hcj : c j = 0 := by
        by_contra hne; exact hj.2 ⟨hj0, hne⟩
      simp [hcj])]
    have hj0_not : j0 ∉ F := by simp [F, j0]
    rw [Finset.sum_insert hj0_not]
    have h0 : (c j0 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((2 * (j0.val : ℝ)) / (o : ℝ)) = 1 := by
      simp [j0, hc0]
    rw [h0]
    have hF_le : ∑ j ∈ F, (c j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ)) ≤
        ∑ _j ∈ F, R := by
      apply Finset.sum_le_sum; intro j hj
      have hj_ne : c j ≠ 0 := (Finset.mem_filter.mp hj).2.2
      have hj_deg : j.val ≤ b_max + 1 := by
        by_contra hgt; exact hj_ne (hc_deg j (by omega))
      have hcsq : (c j : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hc_bound j
      have hrpow : ((2 : ℕ) : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ)) ≤ R := by
        dsimp only [R]; simp only [Nat.cast_ofNat]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply div_le_div_of_nonneg_right _ (le_of_lt ho_pos)
        have : (j.val : ℝ) ≤ ((b_max + 1 : ℕ) : ℝ) := by exact_mod_cast hj_deg
        linarith
      calc (c j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ))
          ≤ 1 * R := mul_le_mul hcsq hrpow (Real.rpow_nonneg (by positivity) _) (by norm_num)
        _ = R := one_mul R
    rw [Finset.sum_const, nsmul_eq_mul] at hF_le
    have hcard_R : (F.card : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by exact_mod_cast hc_card
    have hR_nn : 0 ≤ R := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have hsum_nn : 0 ≤ ∑ j : Fin o, (c j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ ((2 * (j.val : ℝ)) / (o : ℝ)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
  have hdet_sq_le : |(A.det : ℝ)| ^ 2 ≤ (1 + ((2 * B : ℕ) : ℝ) * R) ^ o :=
    le_trans hhad (pow_le_pow_left₀ hsum_nn hsum_le o)
  -- 4. Pure-ℕ condition (2*B)^o * 2^(2*(b_max+1)) < (q^2 - 1)^o implies (1 + 2*B * R)^o < q^(2*o) ≤ (2^k - q^o)^2!
  have hbase_lt : 1 + ((2 * B : ℕ) : ℝ) * R < (q : ℝ) ^ 2 := by
    have hpow_lt : (((2 * B : ℕ) : ℝ) * R) ^ o < ((q : ℝ) ^ 2 - 1) ^ o := by
      rw [mul_pow]
      have hRo : R ^ o = (2 : ℝ) ^ (2 * (b_max + 1)) := by
        dsimp only [R]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            div_mul_cancel₀ _ (ne_of_gt ho_pos),
            show (2 : ℝ) * ((b_max + 1 : ℕ) : ℝ) = ((2 * (b_max + 1) : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
      rw [hRo]
      have hq2_ge1 : 1 ≤ q ^ 2 := by nlinarith
      have hcondR : (((2 * B) ^ o * 2 ^ (2 * (b_max + 1)) : ℕ) : ℝ) < (((q ^ 2 - 1) ^ o : ℕ) : ℝ) := by
        exact_mod_cast hcond
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hq2_ge1] at hcondR
      simpa using hcondR
    by_contra hge; push Not at hge
    have h1 : (q : ℝ) ^ 2 - 1 ≤ ((2 * B : ℕ) : ℝ) * R := by linarith
    have hq2_nn : (0 : ℝ) ≤ (q : ℝ) ^ 2 - 1 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    have := pow_le_pow_left₀ hq2_nn h1 o
    linarith
  have hpow_lt_q : (1 + ((2 * B : ℕ) : ℝ) * R) ^ o < ((q : ℝ) ^ 2) ^ o :=
    pow_lt_pow_left₀ hbase_lt (by have : 0 ≤ R := Real.rpow_nonneg (by norm_num) _; positivity) (by omega)
  have hD_ge : (q : ℝ) ^ o ≤ ((2 ^ k - q ^ o : ℕ) : ℝ) := by
    have : q ^ o ≤ 2 ^ k - q ^ o := by omega
    exact_mod_cast this
  have hD_sq_ge : ((q : ℝ) ^ 2) ^ o ≤ ((2 ^ k - q ^ o : ℕ) : ℝ) ^ 2 := by
    calc ((q : ℝ) ^ 2) ^ o = ((q : ℝ) ^ o) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ((2 ^ k - q ^ o : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hD_ge 2
  have hle_abs : ((2 ^ k - q ^ o : ℕ) : ℝ) ≤ |(A.det : ℝ)| := by
    have h1 : (2 ^ k - q ^ o : ℕ) ≤ Int.natAbs A.det :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) (Int.natCast_dvd.mp hdvd_det)
    have h2 : ((2 ^ k - q ^ o : ℕ) : ℝ) ≤ ((Int.natAbs A.det : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((Int.natAbs A.det : ℕ) : ℝ) = |(A.det : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h3]; exact h2
  have hsq_le : ((2 ^ k - q ^ o : ℕ) : ℝ) ^ 2 ≤ |(A.det : ℝ)| ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hle_abs 2
  linarith

/-! ### Pillar 3: Grand Unification — General Prime-Power `(p₀, q₀)`-Collatz `m`-Circuits -/


/-- Companion matrix of `Φ_{p * L}(T) = ∑_{u=0}^{p-1} T^{u * L}` of size `d = (p - 1) * L` over `ℤ`. -/
private def companionPrimePow (p L : ℕ) : Matrix (Fin ((p - 1) * L)) (Fin ((p - 1) * L)) ℤ :=
  Matrix.of fun i l =>
    if l.val + 1 = (p - 1) * L then (if i.val % L = 0 then -1 else 0)
    else if i.val = l.val + 1 then 1
    else 0

/-- Helper: the `(i, t)` basis vector entry for `t : ℕ` (reduced mod `p * L`). -/
private def primePowVecEntry (p L i t : ℕ) : ℤ :=
  let r := t % (p * L)
  if r < (p - 1) * L then (if i = r then 1 else 0)
  else if i % L = r - (p - 1) * L then -1 else 0

/-- Sum of `primePowVecEntry p L i (u * L + k)` over `u : Fin p` is identically `0` for `i < (p - 1) * L`. -/
private lemma primePowVecEntry_sum_zero {p L : ℕ} (hp : 2 ≤ p) (hL : 1 ≤ L)
    (i k : ℕ) (hi : i < (p - 1) * L) :
    ∑ u : Fin p, primePowVecEntry p L i (u.val * L + k) = 0 := by
  have hpL : 0 < p * L := Nat.mul_pos (by omega) hL
  have hmodL : ∀ u : Fin p, ((u.val * L + k) % (p * L)) % L = k % L := by
    intro u
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left L p), Nat.add_mod, Nat.mul_mod_left, zero_add,
      Nat.mod_mod]
  by_cases him : i % L = k % L
  · -- Exactly one u gives r = (p - 1) * L + k % L (contributing -1),
    -- and exactly one u gives r = i (contributing +1).
    have hsub_mul : (p - 1) * L + L = p * L := by
      calc (p - 1) * L + L = (p - 1 + 1) * L := by ring
        _ = p * L := by rw [Nat.sub_add_cancel (by omega)]
    have hq_div : ∀ u : Fin p, ((u.val * L + k) % (p * L)) / L = (u.val + k / L) % p := by
      intro u
      have h1 : (u.val * L + k) = (u.val + k / L) * L + k % L := by
        have := Nat.div_add_mod k L
        nlinarith
      have h2 : (u.val + k / L) * L + k % L =
          ((u.val + k / L) / p) * (p * L) + ((u.val + k / L) % p) * L + k % L := by
        have := Nat.div_add_mod (u.val + k / L) p
        nlinarith
      have hlt : ((u.val + k / L) % p) * L + k % L < p * L := by
        have h1' : (u.val + k / L) % p + 1 ≤ p := Nat.mod_lt _ (by omega)
        have h2' : k % L < L := Nat.mod_lt _ hL
        nlinarith
      have hmod : (u.val * L + k) % (p * L) = ((u.val + k / L) % p) * L + k % L := by
        rw [h1, h2, add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [hmod, mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt (Nat.mod_lt _ hL), add_zero]
    -- Solve (u + k/L) % p = p - 1 and (u + k/L) % p = i / L
    set qk := k / L % p
    have hqk : qk < p := Nat.mod_lt _ (by omega)
    set uNeg : Fin p := ⟨(p - 1 + p - qk) % p, Nat.mod_lt _ (by omega)⟩
    have hi_div : i / L < p - 1 := by
      by_contra h
      push Not at h
      have h1 : (p - 1) * L ≤ L * (i / L) := by rw [mul_comm L (i / L)]; exact Nat.mul_le_mul_right L h
      have h2 := Nat.div_add_mod i L
      omega
    set uPos : Fin p := ⟨(i / L + p - qk) % p, Nat.mod_lt _ (by omega)⟩
    have hu_neg_q : (uNeg.val + k / L) % p = p - 1 := by
      dsimp only [uNeg]
      rw [Nat.add_mod, Nat.mod_mod]
      change ((p - 1 + p - qk) % p + qk) % p = p - 1
      rw [Nat.mod_add_mod]
      have : p - 1 + p - qk + qk = (p - 1) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hu_pos_q : (uPos.val + k / L) % p = i / L := by
      dsimp only [uPos]
      rw [Nat.add_mod, Nat.mod_mod]
      change ((i / L + p - qk) % p + qk) % p = i / L
      rw [Nat.mod_add_mod]
      have : i / L + p - qk + qk = i / L + p :=
        Nat.sub_add_cancel (le_trans (le_of_lt hqk) (Nat.le_add_left p (i / L)))
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hne : uNeg ≠ uPos := by
      intro h
      have := congr_arg (fun u : Fin p => (u.val + k / L) % p) h
      rw [hu_neg_q, hu_pos_q] at this
      omega
    have hterm : ∀ u : Fin p,
        primePowVecEntry p L i (u.val * L + k) =
          (if u = uNeg then (-1 : ℤ) else 0) + (if u = uPos then 1 else 0) := by
      intro u
      dsimp only [primePowVecEntry]
      have hq := hq_div u
      have hm := hmodL u
      have hdecomp : (u.val * L + k) % (p * L) = ((u.val + k / L) % p) * L + k % L := by
        have := Nat.div_add_mod ((u.val * L + k) % (p * L)) L
        rw [hq, hm] at this
        nlinarith
      rw [hdecomp]
      by_cases hu1 : u = uNeg
      · subst hu1
        rw [hu_neg_q]
        have hlt : ¬ ((p - 1) * L + k % L < (p - 1) * L) := by omega
        have hsub : (p - 1) * L + k % L - (p - 1) * L = k % L := by omega
        rw [ite_eq_right hlt, hsub, ite_eq_left him, ite_eq_left rfl, ite_eq_right hne, add_zero]
      · by_cases hu2 : u = uPos
        · subst hu2
          rw [hu_pos_q]
          have hlt : i / L * L + k % L < (p - 1) * L := by
            have := Nat.div_add_mod i L
            have : L * (i / L) = i / L * L := mul_comm _ _
            omega
          have heq : i = i / L * L + k % L := by
            have := Nat.div_add_mod i L
            have : L * (i / L) = i / L * L := mul_comm _ _
            omega
          rw [ite_eq_left hlt, ite_eq_left heq, ite_eq_right (Ne.symm hne), ite_eq_left rfl, zero_add]
        · rw [ite_eq_right hu1, ite_eq_right hu2, add_zero]
          have hne_neg : (u.val + k / L) % p ≠ p - 1 := by
            intro h
            apply hu1
            ext
            have h1 : (u.val + qk) % p = (uNeg.val + qk) % p := by
              rw [show qk = k / L % p from rfl, Nat.add_mod_mod, Nat.add_mod_mod, h, hu_neg_q]
            have h2 : u.val < p := u.isLt
            have h3 : uNeg.val < p := uNeg.isLt
            by_cases ha : u.val + qk < p <;> by_cases hb : uNeg.val + qk < p
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h1; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          have hne_pos : (u.val + k / L) % p ≠ i / L := by
            intro h
            apply hu2
            ext
            have h1 : (u.val + qk) % p = (uPos.val + qk) % p := by
              rw [show qk = k / L % p from rfl, Nat.add_mod_mod, Nat.add_mod_mod, h, hu_pos_q]
            have h2 : u.val < p := u.isLt
            have h3 : uPos.val < p := uPos.isLt
            by_cases ha : u.val + qk < p <;> by_cases hb : uPos.val + qk < p
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h1; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          have hlt_q : (u.val + k / L) % p < p - 1 := by
            have := Nat.mod_lt (u.val + k / L) (by omega : 0 < p)
            omega
          have hlt : ((u.val + k / L) % p) * L + k % L < (p - 1) * L := by
            have : ((u.val + k / L) % p + 1) ≤ p - 1 := by omega
            have : k % L < L := Nat.mod_lt _ hL
            nlinarith
          have hne_i : i ≠ ((u.val + k / L) % p) * L + k % L := by
            intro heq
            have hdiv := congr_arg (· / L) heq
            rw [mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt (Nat.mod_lt _ hL), add_zero] at hdiv
            exact hne_pos hdiv.symm
          rw [ite_eq_left hlt, ite_eq_right hne_i]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  · -- i % L ≠ k % L: every term is 0!
    have hsub_mul : (p - 1) * L + L = p * L := by
      calc (p - 1) * L + L = (p - 1 + 1) * L := by ring
        _ = p * L := by rw [Nat.sub_add_cancel (by omega)]
    apply Finset.sum_eq_zero
    intro u _
    dsimp only [primePowVecEntry]
    have hm := hmodL u
    by_cases hlt : (u.val * L + k) % (p * L) < (p - 1) * L
    · rw [ite_eq_left hlt]
      have hne : i ≠ (u.val * L + k) % (p * L) := fun h => him (by rw [h, hm])
      rw [ite_eq_right hne]
    · rw [ite_eq_right hlt]
      have hmod_sub : ((u.val * L + k) % (p * L) - (p - 1) * L) = k % L := by
        have hlt_all : (u.val * L + k) % (p * L) < p * L := Nat.mod_lt _ hpL
        have hsub_lt : (u.val * L + k) % (p * L) - (p - 1) * L < L := by omega
        have hadd : (u.val * L + k) % (p * L) =
            (p - 1) * L + ((u.val * L + k) % (p * L) - (p - 1) * L) := by omega
        have := congr_arg (· % L) hadd
        rw [hm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at this
        exact this.symm
      rw [hmod_sub, ite_eq_right him]

/-- Exact entry formula for ALL powers `k : ℕ` of `companionPrimePow p L`. -/
private lemma companionPrimePow_pow_apply {p L : ℕ} (hp : 2 ≤ p) (hL : 1 ≤ L) :
    ∀ k : ℕ, ∀ i l : Fin ((p - 1) * L),
      ((companionPrimePow p L) ^ k) i l = primePowVecEntry p L i.val (l.val + k) := by
  have hsub_mul : (p - 1) * L + L = p * L := by
    calc (p - 1) * L + L = (p - 1 + 1) * L := by ring
      _ = p * L := by rw [Nat.sub_add_cancel (by omega)]
  have hd_le : (p - 1) * L < p * L := by omega
  intro k
  induction k with
  | zero =>
    intro i l
    simp only [pow_zero, Matrix.one_apply, add_zero, primePowVecEntry]
    have hlt1 : l.val < p * L := lt_trans l.isLt hd_le
    rw [Nat.mod_eq_of_lt hlt1, ite_eq_left l.isLt]
    by_cases h : i = l
    · subst h; simp
    · have hne : i.val ≠ l.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  | succ k ih =>
    intro i l
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih i]
    by_cases hlast : l.val + 1 = (p - 1) * L
    · -- Last column: entry (j, l) is -1 iff j % L = 0, i.e., j = u * L for u ∈ {0, ..., p - 2}
      have hcol : ∀ j : Fin ((p - 1) * L),
          companionPrimePow p L j l = if j.val % L = 0 then -1 else 0 := fun j => by
        simp [companionPrimePow, hlast]
      simp_rw [hcol, mul_ite, mul_neg, mul_one, mul_zero]
      -- Sum over j with j % L = 0 equals ∑_{u : Fin (p - 1)} -primePowVecEntry(i, u * L + k)
      have hsum_eq : ∑ j : Fin ((p - 1) * L),
          (if j.val % L = 0 then -primePowVecEntry p L i.val (j.val + k) else 0) =
          ∑ u : Fin (p - 1), -primePowVecEntry p L i.val (u.val * L + k) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => ⟨j.val / L, by
            by_contra h; push Not at h
            have h1 : (p - 1) * L ≤ L * (j.val / L) := by rw [mul_comm L (j.val / L)]; exact Nat.mul_le_mul_right L h
            have := Nat.div_add_mod j.val L; have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          have hm1 : j₁.val % L = 0 := (Finset.mem_filter.mp hj₁).2
          have hm2 : j₂.val % L = 0 := (Finset.mem_filter.mp hj₂).2
          have hd_eq : j₁.val / L = j₂.val / L := congr_arg Fin.val heq
          ext
          have := Nat.div_add_mod j₁.val L
          have := Nat.div_add_mod j₂.val L
          nlinarith
        · intro u _
          refine ⟨⟨u.val * L, by nlinarith [u.isLt]⟩, ?_, ?_⟩
          · simp [Finset.mem_filter]
          · ext; dsimp; exact Nat.mul_div_cancel u.val hL
        · intro j hj
          have hm : j.val % L = 0 := (Finset.mem_filter.mp hj).2
          have hmul : j.val / L * L = j.val := by
            have := Nat.div_add_mod j.val L
            nlinarith
          rw [hmul]
      rw [hsum_eq, Finset.sum_neg_distrib]
      have htot := primePowVecEntry_sum_zero hp hL i.val k i.isLt
      have hsplit : ∑ u : Fin p, primePowVecEntry p L i.val (u.val * L + k) =
          (∑ u : Fin (p - 1), primePowVecEntry p L i.val (u.val * L + k)) +
          primePowVecEntry p L i.val ((p - 1) * L + k) := by
        have hp_eq : (p - 1) + 1 = p := by omega
        have h1 : ∑ u : Fin p, primePowVecEntry p L i.val (u.val * L + k) =
            ∑ u : Fin ((p - 1) + 1), primePowVecEntry p L i.val (u.val * L + k) :=
          Finset.sum_equiv (finCongr hp_eq.symm) (fun _ => by simp) (fun _ _ => by simp)
        rw [h1, Fin.sum_univ_castSucc]
        simp
      rw [hsplit] at htot
      have hneg := neg_eq_of_add_eq_zero_right htot
      rw [hneg]
      have harg : (p - 1) * L + k = l.val + (k + 1) := by omega
      rw [harg]
    · -- Non-last column: l + 1 < (p - 1) * L
      set l' : Fin ((p - 1) * L) := ⟨l.val + 1, by omega⟩
      have hcol : ∀ j : Fin ((p - 1) * L),
          companionPrimePow p L j l = if j = l' then 1 else 0 := by
        intro j
        simp only [companionPrimePow, Matrix.of_apply, hlast, ↓reduceIte]
        by_cases h : j = l'
        · subst h; simp [l']
        · have hne : j.val ≠ l.val + 1 := fun hv => h (Fin.ext hv)
          simp [h, hne]
      simp_rw [hcol, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ l']
      simp only [Finset.mem_univ, ↓reduceIte, l']
      have harg : l.val + 1 + k = l.val + (k + 1) := by omega
      rw [harg]

/-- `companionPrimePow p L` satisfies `∑_{u=0}^{p-1} C^(u * L) = 0`. -/
private lemma companionPrimePow_sum_pow_zero {p L : ℕ} (hp : 2 ≤ p) (hL : 1 ≤ L) :
    ∑ u : Fin p, (companionPrimePow p L) ^ (u.val * L) = 0 := by
  ext i l
  rw [Matrix.sum_apply, Matrix.zero_apply]
  have hterm : ∀ u : Fin p, ((companionPrimePow p L) ^ (u.val * L)) i l =
      primePowVecEntry p L i.val (u.val * L + l.val) := by
    intro u
    rw [companionPrimePow_pow_apply hp hL (u.val * L) i l, add_comm]
  simp_rw [hterm]
  exact primePowVecEntry_sum_zero hp hL i.val l.val i.isLt

/-- For prime `p`, `a ≥ 1`, `L = p^(a - 1)`, `d = (p - 1) * L`, and nonzero `c : Fin d → ℤ`,
    `det(∑ c_k C^k) ≠ 0`. -/
private lemma companionPrimePow_poly_det_ne_zero {p a : ℕ} (hp : Nat.Prime p) (ha : 1 ≤ a)
    (c : Fin ((p - 1) * p ^ (a - 1)) → ℤ)
    (hc : ∃ k : Fin ((p - 1) * p ^ (a - 1)), c k ≠ 0) :
    (∑ k : Fin ((p - 1) * p ^ (a - 1)),
      c k • (companionPrimePow p (p ^ (a - 1))) ^ k.val).det ≠ 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hL : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
  have ha_eq : (a - 1) + 1 = a := by omega
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  set CQ : Matrix (Fin ((p - 1) * p ^ (a - 1))) (Fin ((p - 1) * p ^ (a - 1))) ℚ :=
    (companionPrimePow p (p ^ (a - 1))).map (Int.castRingHom ℚ)
  have hΦ_irred : Irreducible (Polynomial.cyclotomic (p ^ a) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hpa_pos
  have hΦ_eq : Polynomial.cyclotomic (p ^ a) ℚ =
      ∑ u ∈ Finset.range p, ((Polynomial.X : Polynomial ℚ) ^ p ^ (a - 1)) ^ u := by
    rw [← ha_eq]
    exact Polynomial.cyclotomic_prime_pow_eq_geom_sum hp
  set Q : Polynomial ℚ :=
    ∑ k : Fin ((p - 1) * p ^ (a - 1)), Polynomial.C (c k : ℚ) * Polynomial.X ^ k.val
  have hQ_ne : Q ≠ 0 := by
    rcases hc with ⟨k₀, hk₀⟩
    intro h0
    have hcoeff : Q.coeff k₀.val = 0 := by rw [h0, Polynomial.coeff_zero]
    have hsum_coeff : Q.coeff k₀.val =
        ∑ k : Fin ((p - 1) * p ^ (a - 1)),
          (Polynomial.C (c k : ℚ) * Polynomial.X ^ k.val).coeff k₀.val :=
      map_sum (Polynomial.lcoeff ℚ k₀.val) _ _
    rw [hsum_coeff] at hcoeff
    have hterm : ∀ k : Fin ((p - 1) * p ^ (a - 1)),
        (Polynomial.C (c k : ℚ) * Polynomial.X ^ k.val).coeff k₀.val =
          if k = k₀ then (c k₀ : ℚ) else 0 := by
      intro k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : k = k₀
      · subst h; simp
      · have hne : k₀.val ≠ k.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hne]
    simp_rw [hterm] at hcoeff
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
    exact hk₀ (Int.cast_eq_zero.mp hcoeff)
  have hQ_deg : Q.natDegree < (p - 1) * p ^ (a - 1) := by
    have hd_pos : 1 ≤ (p - 1) * p ^ (a - 1) := Nat.mul_pos (by omega) hL
    have hle : Q.natDegree ≤ (p - 1) * p ^ (a - 1) - 1 := by
      calc Q.natDegree
          ≤ Finset.univ.sup (fun k : Fin ((p - 1) * p ^ (a - 1)) =>
              (Polynomial.C (c k : ℚ) * Polynomial.X ^ k.val).natDegree) :=
            Polynomial.natDegree_sum_le _ _
        _ ≤ (p - 1) * p ^ (a - 1) - 1 := by
            apply Finset.sup_le
            intro k _
            calc (Polynomial.C (c k : ℚ) * Polynomial.X ^ k.val).natDegree
                ≤ (Polynomial.C (c k : ℚ)).natDegree + (Polynomial.X ^ k.val).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + k.val := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
              _ ≤ (p - 1) * p ^ (a - 1) - 1 := by omega
    omega
  have hΦ_deg : (Polynomial.cyclotomic (p ^ a) ℚ).natDegree = (p - 1) * p ^ (a - 1) := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp (by omega), mul_comm]
  have hnot_dvd : ¬ (Polynomial.cyclotomic (p ^ a) ℚ ∣ Q) := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQ_ne
    omega
  have hcop : IsCoprime (Polynomial.cyclotomic (p ^ a) ℚ) Q :=
    (hΦ_irred.coprime_iff_not_dvd).mpr hnot_dvd
  rcases hcop with ⟨U, V, hUV⟩
  have hCQ_pow : ∀ k : ℕ, CQ ^ k = ((companionPrimePow p (p ^ (a - 1))) ^ k).map (Int.castRingHom ℚ) := by
    intro k
    induction k with
    | zero =>
      ext i l
      simp only [pow_zero, Matrix.one_apply, Matrix.map_apply]
      split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i l
      simp [CQ, Matrix.mul_apply]
  have hΦ_zero : Polynomial.aeval CQ (Polynomial.cyclotomic (p ^ a) ℚ) = 0 := by
    rw [hΦ_eq, map_sum]
    have hcast : ∑ u ∈ Finset.range p,
        Polynomial.aeval CQ (((Polynomial.X : Polynomial ℚ) ^ p ^ (a - 1)) ^ u) =
        (∑ u : Fin p, (companionPrimePow p (p ^ (a - 1))) ^ (u.val * p ^ (a - 1))).map (Int.castRingHom ℚ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun u =>
        Polynomial.aeval CQ (((Polynomial.X : Polynomial ℚ) ^ p ^ (a - 1)) ^ u))]
      ext i l
      simp only [Matrix.sum_apply, Matrix.map_apply, map_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [map_pow, map_pow, Polynomial.aeval_X, ← pow_mul, mul_comm (p ^ (a - 1)) u.val,
        hCQ_pow (u.val * p ^ (a - 1)), Matrix.map_apply]
    rw [hcast, companionPrimePow_sum_pow_zero hp2 hL]
    ext i l; simp
  have hQ_eval : Polynomial.aeval CQ Q =
      (∑ k : Fin ((p - 1) * p ^ (a - 1)),
        c k • (companionPrimePow p (p ^ (a - 1))) ^ k.val).map (Int.castRingHom ℚ) := by
    rw [map_sum]
    ext i l
    simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
      Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
    apply Finset.sum_congr rfl
    intro k _
    simp [hCQ_pow k.val]
  have h1 := congr_arg (Polynomial.aeval CQ) hUV
  rw [map_add, map_mul, map_mul, map_one, hΦ_zero, mul_zero, zero_add, hQ_eval] at h1
  intro hdet0
  have hdetQ : ((∑ k : Fin ((p - 1) * p ^ (a - 1)),
      c k • (companionPrimePow p (p ^ (a - 1))) ^ k.val).map (Int.castRingHom ℚ)).det = 0 := by
    have hmap : ((Int.castRingHom ℚ) (∑ k : Fin ((p - 1) * p ^ (a - 1)),
        c k • (companionPrimePow p (p ^ (a - 1))) ^ k.val).det) =
        ((∑ k : Fin ((p - 1) * p ^ (a - 1)),
          c k • (companionPrimePow p (p ^ (a - 1))) ^ k.val).map (Int.castRingHom ℚ)).det :=
      RingHom.map_det (Int.castRingHom ℚ) _
    rw [← hmap, hdet0, map_zero]
  have hdet1 := congr_arg Matrix.det h1
  rw [Matrix.det_mul, hdetQ, mul_zero, Matrix.det_one] at hdet1
  exact zero_ne_one hdet1

/-- Companion-matrix adjugate divisibility for `companionPrimePow p L`. -/
private lemma companionPrimePow_poly_det_dvd {p L M : ℕ} (hp : 2 ≤ p) (hL : 1 ≤ L)
    (c : Fin ((p - 1) * L) → ℤ) (t : ZMod M)
    (ht_cyclo : ∑ u : Fin p, t ^ (u.val * L) = 0)
    (ht_poly : ∑ k : Fin ((p - 1) * L), (c k : ZMod M) * t ^ k.val = 0) :
    (M : ℤ) ∣ (∑ k : Fin ((p - 1) * L), c k • (companionPrimePow p L) ^ k.val).det := by
  have hd : 1 ≤ (p - 1) * L := Nat.mul_pos (by omega) hL
  set C : Matrix (Fin ((p - 1) * L)) (Fin ((p - 1) * L)) ℤ := companionPrimePow p L
  set A : Matrix (Fin ((p - 1) * L)) (Fin ((p - 1) * L)) ℤ :=
    ∑ k : Fin ((p - 1) * L), c k • C ^ k.val
  set AM : Matrix (Fin ((p - 1) * L)) (Fin ((p - 1) * L)) (ZMod M) :=
    A.map (Int.castRingHom (ZMod M))
  set CM : Matrix (Fin ((p - 1) * L)) (Fin ((p - 1) * L)) (ZMod M) :=
    C.map (Int.castRingHom (ZMod M))
  set v : Fin ((p - 1) * L) → ZMod M := fun i => t ^ i.val
  have hCTv : CM.transpose.mulVec v = t • v := by
    ext l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, v]
    by_cases hlast : l.val + 1 = (p - 1) * L
    · have hcol : ∀ i : Fin ((p - 1) * L),
          CM i l = if i.val % L = 0 then (-1 : ZMod M) else 0 := fun i => by
        simp only [CM, C, Matrix.map_apply, companionPrimePow, Matrix.of_apply, hlast, ↓reduceIte]
        split_ifs <;> simp
      simp_rw [hcol, ite_mul, neg_one_mul, zero_mul]
      have hsum_eq : ∑ i : Fin ((p - 1) * L), (if i.val % L = 0 then -t ^ i.val else 0) =
          ∑ u : Fin (p - 1), -t ^ (u.val * L) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => ⟨i.val / L, by
            by_contra h; push Not at h
            have h1 : (p - 1) * L ≤ L * (i.val / L) := by rw [mul_comm L (i.val / L)]; exact Nat.mul_le_mul_right L h
            have := Nat.div_add_mod i.val L; have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ heq
          have hm1 : i₁.val % L = 0 := (Finset.mem_filter.mp hi₁).2
          have hm2 : i₂.val % L = 0 := (Finset.mem_filter.mp hi₂).2
          have hd_eq : i₁.val / L = i₂.val / L := congr_arg Fin.val heq
          ext
          have := Nat.div_add_mod i₁.val L; have := Nat.div_add_mod i₂.val L; nlinarith
        · intro u _
          refine ⟨⟨u.val * L, by nlinarith [u.isLt]⟩, by simp [Finset.mem_filter], ?_⟩
          ext; dsimp; exact Nat.mul_div_cancel u.val hL
        · intro i hi
          have hm : i.val % L = 0 := (Finset.mem_filter.mp hi).2
          have hmul : i.val / L * L = i.val := by have := Nat.div_add_mod i.val L; nlinarith
          rw [hmul]
      rw [hsum_eq, Finset.sum_neg_distrib]
      have hp_eq : (p - 1) + 1 = p := by omega
      have hsplit : ∑ u : Fin p, t ^ (u.val * L) =
          (∑ u : Fin (p - 1), t ^ (u.val * L)) + t ^ ((p - 1) * L) := by
        have h1 : ∑ u : Fin p, t ^ (u.val * L) = ∑ u : Fin ((p - 1) + 1), t ^ (u.val * L) :=
          Finset.sum_equiv (finCongr hp_eq.symm) (fun _ => by simp) (fun _ _ => by simp)
        rw [h1, Fin.sum_univ_castSucc]; simp
      rw [hsplit] at ht_cyclo
      have hpow : t * t ^ l.val = t ^ ((p - 1) * L) := by rw [← pow_succ', hlast]
      rw [hpow]
      exact neg_eq_of_add_eq_zero_right ht_cyclo
    · set l' : Fin ((p - 1) * L) := ⟨l.val + 1, by omega⟩
      have hcol : ∀ i : Fin ((p - 1) * L), CM i l = if i = l' then 1 else 0 := by
        intro i
        simp only [CM, C, Matrix.map_apply, companionPrimePow, Matrix.of_apply, hlast, ↓reduceIte]
        by_cases h : i = l'
        · subst h; simp [l']
        · have hne : i.val ≠ l.val + 1 := fun hv => h (Fin.ext hv)
          simp [h, hne]
      simp_rw [hcol, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ l']
      simp only [Finset.mem_univ, ↓reduceIte, l']
      rw [pow_succ']
  have hCTpow : ∀ k : ℕ, (CM.transpose ^ k).mulVec v = (t ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hCTv, smul_smul,
        mul_comm (t ^ k) t, ← pow_succ']
  have hCM_pow : ∀ k : ℕ, (C ^ k).map (Int.castRingHom (ZMod M)) = CM ^ k := by
    intro k
    induction k with
    | zero =>
      ext i l
      simp only [pow_zero, Matrix.one_apply, Matrix.map_apply]
      split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext i l
      simp [CM, Matrix.mul_apply]
  have hAMv : AM.transpose.mulVec v = 0 := by
    have hAM_eq : AM.transpose = ∑ k : Fin ((p - 1) * L), (c k : ZMod M) • CM.transpose ^ k.val := by
      ext i l
      simp only [AM, A, Matrix.transpose_apply, Matrix.map_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      have h1 : (Int.castRingHom (ZMod M)) ((C ^ k.val) l i) = (CM ^ k.val) l i := by
        rw [← hCM_pow k.val]; rfl
      rw [h1]
      have h2 : (CM ^ k.val) l i = (CM ^ k.val).transpose i l := rfl
      rw [h2, Matrix.transpose_pow]
    rw [hAM_eq]
    ext i
    simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    have hterm : ∀ k : Fin ((p - 1) * L), (c k : ZMod M) * (CM.transpose ^ k.val).mulVec v i =
        ((c k : ZMod M) * t ^ k.val) * v i := by
      intro k
      rw [hCTpow k.val, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, ht_poly, zero_mul]
  have hdet0 : AM.det = 0 := by
    have h := congr_arg (Matrix.mulVec (Matrix.adjugate AM.transpose)) hAMv
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h
    have h0 := congr_fun h ⟨0, hd⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, pow_zero, mul_one,
      Matrix.det_transpose] at h0
    exact h0
  have hcast0 : (A.det : ZMod M) = 0 := by
    have hmap : (Int.castRingHom (ZMod M)) A.det = AM.det :=
      RingHom.map_det (Int.castRingHom (ZMod M)) A
    simpa [hdet0] using hmap
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd A.det M).mp hcast0

/-- Pure real Hadamard bound on `det(∑ c_k C^k)` for `companionPrimePow p L` when `∀ k, |c_k| ≤ B`. -/
private lemma companionPrimePow_poly_hadamard_bound {p L : ℕ} (hp : 2 ≤ p) (hL : 1 ≤ L)
    (c : Fin ((p - 1) * L) → ℤ) (B : ℕ) (hcB : ∀ k : Fin ((p - 1) * L), |c k| ≤ (B : ℤ)) :
    (∑ k : Fin ((p - 1) * L), c k • (companionPrimePow p L) ^ k.val).det.natAbs ^ 2 ≤
      (4 * ((p - 1) * L)) ^ ((p - 1) * L) * B ^ (2 * ((p - 1) * L)) := by
  have hsub_mul : (p - 1) * L + L = p * L := by
    calc (p - 1) * L + L = (p - 1 + 1) * L := by ring
      _ = p * L := by rw [Nat.sub_add_cancel (by omega)]
  have hd_lt : (p - 1) * L < p * L := by omega
  set A : Matrix (Fin ((p - 1) * L)) (Fin ((p - 1) * L)) ℤ :=
    ∑ k : Fin ((p - 1) * L), c k • (companionPrimePow p L) ^ k.val
  set AR : Matrix (Fin ((p - 1) * L)) (Fin ((p - 1) * L)) ℝ := A.map (Int.castRingHom ℝ)
  have hentry : ∀ i l : Fin ((p - 1) * L), |A i l| ≤ 2 * (B : ℤ) := by
    intro i l
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hrew : ∀ k : Fin ((p - 1) * L), c k * ((companionPrimePow p L) ^ k.val) i l =
        (if (l.val + k.val) % (p * L) = i.val then c k else 0) +
        (if (l.val + k.val) % (p * L) = (p - 1) * L + i.val % L then -c k else 0) := by
      intro k
      rw [companionPrimePow_pow_apply hp hL k.val i l]
      dsimp only [primePowVecEntry]
      set r := (l.val + k.val) % (p * L)
      by_cases hlt : r < (p - 1) * L
      · have hne2 : r ≠ (p - 1) * L + i.val % L := by omega
        rw [ite_eq_left hlt, ite_eq_right hne2, add_zero]
        by_cases heq : i.val = r
        · rw [ite_eq_left heq, ite_eq_left heq.symm, mul_one]
        · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq), mul_zero]
      · have hne1 : r ≠ i.val := by have := i.isLt; omega
        rw [ite_eq_right hlt, ite_eq_right hne1, zero_add]
        have hiff : i.val % L = r - (p - 1) * L ↔ r = (p - 1) * L + i.val % L := by omega
        by_cases heq : r = (p - 1) * L + i.val % L
        · rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq, mul_neg, mul_one]
        · rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq, mul_zero]
    simp_rw [hrew, Finset.sum_add_distrib]
    have hinj : ∀ k₁ k₂ : Fin ((p - 1) * L),
        (l.val + k₁.val) % (p * L) = (l.val + k₂.val) % (p * L) → k₁ = k₂ := by
      intro k₁ k₂ heq
      ext
      have h1 : l.val + k₁.val < 2 * (p * L) := by have := l.isLt; have := k₁.isLt; omega
      have h2 : l.val + k₂.val < 2 * (p * L) := by have := l.isLt; have := k₂.isLt; omega
      by_cases ha : l.val + k₁.val < p * L <;> by_cases hb : l.val + k₂.val < p * L
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq; omega
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        have := l.isLt; have := k₁.isLt; have := k₂.isLt; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at heq
        have := l.isLt; have := k₁.isLt; have := k₂.isLt; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    have hbound_single : ∀ (target : ℕ) (f : Fin ((p - 1) * L) → ℤ), (∀ k, |f k| ≤ (B : ℤ)) →
        |∑ k : Fin ((p - 1) * L), if (l.val + k.val) % (p * L) = target then f k else 0| ≤ (B : ℤ) := by
      intro target f hf
      by_cases hex : ∃ k₀ : Fin ((p - 1) * L), (l.val + k₀.val) % (p * L) = target
      · rcases hex with ⟨k₀, hk₀⟩
        have hterm : ∀ k : Fin ((p - 1) * L),
            (if (l.val + k.val) % (p * L) = target then f k else 0) =
              if k = k₀ then f k₀ else 0 := by
          intro k
          by_cases h : k = k₀
          · subst h; simp [hk₀]
          · have hne : (l.val + k.val) % (p * L) ≠ target := fun heq =>
              h (hinj k k₀ (heq.trans hk₀.symm))
            simp [h, hne]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hf k₀
      · push Not at hex
        have hzero : ∑ k : Fin ((p - 1) * L), (if (l.val + k.val) % (p * L) = target then f k else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _; simp [hex k]
        rw [hzero, abs_zero]
        exact Nat.cast_nonneg B
    have h1 := hbound_single i.val c hcB
    have h2 := hbound_single ((p - 1) * L + i.val % L) (fun k => -c k) (fun k => by rw [abs_neg]; exact hcB k)
    calc |∑ k : Fin ((p - 1) * L), (if (l.val + k.val) % (p * L) = i.val then c k else 0) +
          ∑ k : Fin ((p - 1) * L), (if (l.val + k.val) % (p * L) = (p - 1) * L + i.val % L then -c k else 0)|
        ≤ |∑ k : Fin ((p - 1) * L), (if (l.val + k.val) % (p * L) = i.val then c k else 0)| +
          |∑ k : Fin ((p - 1) * L), (if (l.val + k.val) % (p * L) = (p - 1) * L + i.val % L then -c k else 0)| :=
            abs_add_le _ _
      _ ≤ (B : ℤ) + (B : ℤ) := by linarith
      _ = 2 * (B : ℤ) := by ring
  -- Step 2: Apply Hadamard's inequality to AR
  have hH := Matrix.abs_det_le_prod_norm_toLp AR
  have hdetAR : AR.det = (A.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) A).symm
  rw [hdetAR] at hH
  have hsq : |(A.det : ℝ)| ^ 2 ≤ ∏ i : Fin ((p - 1) * L), ‖WithLp.toLp 2 (AR i)‖ ^ 2 := by
    have hsq_p : (∏ i : Fin ((p - 1) * L), ‖WithLp.toLp 2 (AR i)‖) ^ 2 =
        ∏ i : Fin ((p - 1) * L), ‖WithLp.toLp 2 (AR i)‖ ^ 2 :=
      (Finset.prod_pow Finset.univ 2 (fun i : Fin ((p - 1) * L) => ‖WithLp.toLp 2 (AR i)‖)).symm
    rw [← hsq_p]
    exact pow_le_pow_left₀ (abs_nonneg _) hH 2
  have hrow : ∀ i : Fin ((p - 1) * L),
      ‖WithLp.toLp 2 (AR i)‖ ^ 2 ≤ ((4 * ((p - 1) * L) : ℕ) : ℝ) * ((B : ℝ) ^ 2) := by
    intro i
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ l : Fin ((p - 1) * L), ‖AR i l‖ ^ 2 ≤ 4 * (B : ℝ) ^ 2 := by
      intro l
      rw [Real.norm_eq_abs, sq_abs]
      have h1 : |(A i l : ℝ)| ≤ 2 * (B : ℝ) := by
        have := hentry i l
        exact_mod_cast this
      have h2 : (A i l : ℝ) ^ 2 ≤ (2 * (B : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hAR : AR i l = (A i l : ℝ) := rfl
      rw [hAR]
      linarith
    calc ∑ l : Fin ((p - 1) * L), ‖AR i l‖ ^ 2
        ≤ ∑ _l : Fin ((p - 1) * L), (4 * (B : ℝ) ^ 2) := Finset.sum_le_sum (fun l _ => hterm l)
      _ = (((p - 1) * L : ℕ) : ℝ) * (4 * (B : ℝ) ^ 2) := by simp
      _ = ((4 * ((p - 1) * L) : ℕ) : ℝ) * (B : ℝ) ^ 2 := by push_cast; ring
  have hprod : ∏ i : Fin ((p - 1) * L), ‖WithLp.toLp 2 (AR i)‖ ^ 2 ≤
      (((4 * ((p - 1) * L)) ^ ((p - 1) * L) * B ^ (2 * ((p - 1) * L)) : ℕ) : ℝ) := by
    have hle1 : ∏ i : Fin ((p - 1) * L), ‖WithLp.toLp 2 (AR i)‖ ^ 2 ≤
        ∏ _i : Fin ((p - 1) * L), (((4 * ((p - 1) * L) : ℕ) : ℝ) * (B : ℝ) ^ 2) := by
      gcongr with i _
      exact hrow i
    calc ∏ i : Fin ((p - 1) * L), ‖WithLp.toLp 2 (AR i)‖ ^ 2
        ≤ ∏ _i : Fin ((p - 1) * L), (((4 * ((p - 1) * L) : ℕ) : ℝ) * (B : ℝ) ^ 2) := hle1
      _ = (((4 * ((p - 1) * L) : ℕ) : ℝ) * (B : ℝ) ^ 2) ^ ((p - 1) * L) := by simp
      _ = (((4 * ((p - 1) * L)) ^ ((p - 1) * L) * B ^ (2 * ((p - 1) * L)) : ℕ) : ℝ) := by
          rw [mul_pow, ← pow_mul, mul_comm 2 ((p - 1) * L)]; push_cast; ring
  have hleR : ((A.det.natAbs ^ 2 : ℕ) : ℝ) ≤
      (((4 * ((p - 1) * L)) ^ ((p - 1) * L) * B ^ (2 * ((p - 1) * L)) : ℕ) : ℝ) := by
    have hnat : ((A.det.natAbs ^ 2 : ℕ) : ℝ) = |(A.det : ℝ)| ^ 2 := by
      rw [sq_abs]; simp
    rw [hnat]
    exact le_trans hsq hprod
  exact_mod_cast hleR

/-- Helper: forward re-indexing `∑_{v : Fin L} f (d + v) * t^v * ∑_{u : Fin p} t^(u * L)` over `Fin (p^a)`. -/
private lemma equalJumpDual_sum_expand {R : Type*} [CommRing R] {p a L : ℕ}
    (hp : 2 ≤ p) (hL : 1 ≤ L) (hm_eq : p * L = p ^ a)
    (f : Fin (p ^ a) → R) (t : R) :
    ∑ v : Fin L,
        f ⟨(p - 1) * L + v.val, by
            have hsub_mul : (p - 1) * L + L = p ^ a := by
              rw [← hm_eq]
              calc (p - 1) * L + L = (p - 1 + 1) * L := by ring
                _ = p * L := by rw [Nat.sub_add_cancel (by omega)]
            have := v.isLt; omega⟩ *
        t ^ v.val * (∑ u : Fin p, t ^ (u.val * L)) =
      ∑ j : Fin (p ^ a),
        f ⟨(p - 1) * L + j.val % L, by
            have hsub_mul : (p - 1) * L + L = p ^ a := by
              rw [← hm_eq]
              calc (p - 1) * L + L = (p - 1 + 1) * L := by ring
                _ = p * L := by rw [Nat.sub_add_cancel (by omega)]
            have := Nat.mod_lt j.val hL; omega⟩ *
          t ^ j.val := by
  have hsub_mul : (p - 1) * L + L = p ^ a := by
    rw [← hm_eq]
    calc (p - 1) * L + L = (p - 1 + 1) * L := by ring
      _ = p * L := by rw [Nat.sub_add_cancel (by omega)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_bij (fun uv _ => ⟨uv.1.val * L + uv.2.val, by
      have h1 : uv.1.val ≤ p - 1 := Nat.le_sub_one_of_lt uv.1.isLt
      have hmul : uv.1.val * L ≤ (p - 1) * L := Nat.mul_le_mul_right L h1
      have h2 := uv.2.isLt; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro uv₁ _ uv₂ _ heq
    have hv : uv₁.1.val * L + uv₁.2.val = uv₂.1.val * L + uv₂.2.val := congr_arg Fin.val heq
    have h2 : uv₁.2.val = uv₂.2.val := by
      have := congr_arg (· % L) hv
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt uv₁.2.isLt, Nat.mod_eq_of_lt uv₂.2.isLt] at this
      exact this
    have h1 : uv₁.1.val = uv₂.1.val :=
      Nat.eq_of_mul_eq_mul_right hL (by omega)
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro j _
    have hdiv : j.val / L < p := by
      by_contra h; push Not at h
      have h1 : p * L ≤ L * (j.val / L) := by rw [mul_comm L (j.val / L)]; exact Nat.mul_le_mul_right L h
      have := Nat.div_add_mod j.val L; have := j.isLt; omega
    refine ⟨(⟨j.val / L, hdiv⟩, ⟨j.val % L, Nat.mod_lt _ hL⟩), Finset.mem_univ _, ?_⟩
    ext; dsimp
    have := Nat.div_add_mod j.val L; nlinarith
  · intro uv _
    dsimp
    have hmod : (uv.1.val * L + uv.2.val) % L = uv.2.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt uv.2.isLt]
    simp only [hmod]
    rw [mul_assoc, ← pow_add, add_comm uv.2.val]

/-- Helper: `p₀`-adic valuation injectivity: if `2 ≤ p₀`, `p₀ ⊥ M₁`, `p₀ ⊥ M₂`, and
    `p₀^u₁ * M₁ = p₀^u₂ * M₂`, then `u₁ = u₂`. -/
private lemma grandUnif_p0_val_eq {p₀ u₁ u₂ M₁ M₂ : ℕ}
    (hp₀ : 2 ≤ p₀) (hc1 : Nat.Coprime p₀ M₁) (hc2 : Nat.Coprime p₀ M₂)
    (heq : p₀ ^ u₁ * M₁ = p₀ ^ u₂ * M₂) : u₁ = u₂ := by
  by_contra hne
  have hp₀_pos : 0 < p₀ := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : p₀ ^ u₁ * M₁ = p₀ ^ u₁ * (p₀ ^ (u₂ - u₁) * M₂) := by
      rw [← mul_assoc, ← pow_add, show u₁ + (u₂ - u₁) = u₂ by omega]; exact heq
    have hM1 : M₁ = p₀ ^ (u₂ - u₁) * M₂ := Nat.eq_of_mul_eq_mul_left (pow_pos hp₀_pos u₁) hmul
    have hdvd : p₀ ∣ M₁ := by
      rw [hM1]
      exact dvd_mul_of_dvd_left (dvd_pow_self p₀ (by omega : u₂ - u₁ ≠ 0)) M₂
    have h1 : p₀ = 1 := Nat.eq_one_of_dvd_one (hc1.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p₀) hdvd)
    omega
  · have hmul : p₀ ^ u₂ * (p₀ ^ (u₁ - u₂) * M₁) = p₀ ^ u₂ * M₂ := by
      rw [← mul_assoc, ← pow_add, show u₂ + (u₁ - u₂) = u₁ by omega]; exact heq
    have hM2 : M₂ = p₀ ^ (u₁ - u₂) * M₁ := (Nat.eq_of_mul_eq_mul_left (pow_pos hp₀_pos u₂) hmul).symm
    have hdvd : p₀ ∣ M₂ := by
      rw [hM2]
      exact dvd_mul_of_dvd_left (dvd_pow_self p₀ (by omega : u₁ - u₂ ≠ 0)) M₁
    have h1 : p₀ = 1 := Nat.eq_one_of_dvd_one (hc2.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p₀) hdvd)
    omega

/-- Helper: general telescoping evaluation in `ZMod Psi` for simultaneously varying `(rv, sv)`. -/
private lemma grandUnif_telescoping_eval {p₀ q₀ m r' s' Psi Er MnegR MnegS : ℕ}
    (hp₀ : 2 ≤ p₀) (hpq : p₀ < q₀) (hm_pos : 0 < m)
    (hleD : q₀ ^ (m * r') ≤ p₀ ^ (m * (r' + s')))
    (rv sv : Fin m → ℕ)
    (hsumR : ∑ i : Fin m, rv i = m * r')
    (hPsi_dvd : Psi ∣ p₀ ^ (m * (r' + s')) - q₀ ^ (m * r'))
    (hPsi_dvd_Bnum : Psi ∣
      ∑ j : Fin m,
        (q₀ ^ rv j - p₀ ^ rv j) *
          q₀ ^ (m * r' - ∑ u : Fin m, if u.val ≤ j.val then rv u else 0) *
          p₀ ^ ((∑ u : Fin m, if u.val < j.val then rv u else 0) +
                (∑ u : Fin m, if u.val < j.val then sv u else 0)))
    (e f : Fin m → ℕ)
    (hMnegR_le : MnegR ≤ Er)
    (he_le : ∀ j : Fin m, e j ≤ Er)
    (hR_eq : ∀ j : Fin m, (∑ u : Fin m, if u.val < j.val then rv u else 0) + MnegR = j.val * r' + e j)
    (hS_eq : ∀ j : Fin m, (∑ u : Fin m, if u.val < j.val then sv u else 0) + MnegS = j.val * s' + f j)
    (hf_step : ∀ j : Fin m, f ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩ ≤ f j + s') :
    ∑ j : Fin m,
      ((q₀ ^ (Er - e j) * p₀ ^ e j *
          (p₀ ^ (f j + s') - p₀ ^ f ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩) : ℕ) : ZMod Psi) *
        (q₀ : ZMod Psi) ^ ((m - j.val) * r') * (p₀ : ZMod Psi) ^ (j.val * (r' + s')) = 0 := by
  set R : Fin m → ℕ := fun j => ∑ u : Fin m, if u.val < j.val then rv u else 0
  set R1 : Fin m → ℕ := fun j => ∑ u : Fin m, if u.val ≤ j.val then rv u else 0
  set S : Fin m → ℕ := fun j => ∑ u : Fin m, if u.val < j.val then sv u else 0
  set Bnum : ℕ := ∑ j : Fin m,
      (q₀ ^ rv j - p₀ ^ rv j) * q₀ ^ (m * r' - R1 j) * p₀ ^ (R j + S j)
  have hR1_eq : ∀ j : Fin m, R1 j = R j + rv j := by
    intro j
    dsimp only [R1, R]
    have hsplit : ∀ u : Fin m,
        (if u.val ≤ j.val then rv u else 0) =
          (if u.val < j.val then rv u else 0) + (if u = j then rv u else 0) := by
      intro u
      by_cases hlt : u.val < j.val
      · have hne : u ≠ j := fun h => by subst h; omega
        simp [hlt, le_of_lt hlt, hne]
      · by_cases heq : u = j
        · subst heq; simp
        · have hgt : ¬ u.val ≤ j.val := by
            intro hle; apply heq; ext; omega
          simp [hlt, hgt, heq]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hR1_le : ∀ j : Fin m, R1 j ≤ m * r' := by
    intro j; rw [← hsumR]; dsimp only [R1]
    exact Finset.sum_le_sum (fun u _ => by split_ifs <;> omega)
  have hR_le : ∀ j : Fin m, R j ≤ m * r' := fun j =>
    le_trans (by rw [hR1_eq j]; omega) (hR1_le j)
  have hB0 : (Bnum : ZMod Psi) = 0 := (ZMod.natCast_eq_zero_iff Bnum Psi).mpr hPsi_dvd_Bnum
  have hDp : ((p₀ ^ (m * (r' + s')) : ℕ) : ZMod Psi) = ((q₀ ^ (m * r') : ℕ) : ZMod Psi) := by
    have h0 : ((p₀ ^ (m * (r' + s')) - q₀ ^ (m * r') : ℕ) : ZMod Psi) = 0 :=
      (ZMod.natCast_eq_zero_iff _ Psi).mpr hPsi_dvd
    rw [Nat.cast_sub hleD] at h0
    exact sub_eq_zero.mp h0
  have hB_split : (Bnum : ZMod Psi) =
      (∑ j : Fin m, (q₀ : ZMod Psi) ^ (m * r' - R j) * (p₀ : ZMod Psi) ^ (R j + S j)) -
      (∑ j : Fin m, (q₀ : ZMod Psi) ^ (m * r' - R1 j) * (p₀ : ZMod Psi) ^ (R1 j + S j)) := by
    dsimp only [Bnum]; push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hle_pq : p₀ ^ rv j ≤ q₀ ^ rv j := Nat.pow_le_pow_left (le_of_lt hpq) _
    rw [Nat.cast_sub hle_pq]; push_cast
    have h1 : m * r' - R j = rv j + (m * r' - R1 j) := by
      have := hR1_eq j; have := hR1_le j; omega
    have h2 : R1 j + S j = rv j + (R j + S j) := by
      have := hR1_eq j; omega
    rw [h1, h2, pow_add, pow_add]; ring
  set sc : ZMod Psi := (p₀ : ZMod Psi) ^ (s' + MnegR + MnegS) * (q₀ : ZMod Psi) ^ (Er - MnegR)
  have hsc_zero : sc * (Bnum : ZMod Psi) = 0 := by rw [hB0, mul_zero]
  rw [hB_split, mul_sub] at hsc_zero
  -- Simplify first sum: sc * ∑ q₀^(m*r' - R j) * p₀^(R j + S j)
  have hsum1 : sc * (∑ j : Fin m, (q₀ : ZMod Psi) ^ (m * r' - R j) * (p₀ : ZMod Psi) ^ (R j + S j)) =
      ∑ j : Fin m,
        (q₀ : ZMod Psi) ^ (Er - e j) * (p₀ : ZMod Psi) ^ e j * (p₀ : ZMod Psi) ^ (f j + s') *
          (q₀ : ZMod Psi) ^ ((m - j.val) * r') * (p₀ : ZMod Psi) ^ (j.val * (r' + s')) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [sc]
    have h1 : (m * r' - R j) + (Er - MnegR) = (Er - e j) + (m - j.val) * r' := by
      have hRj := hR_eq j; have hRle := hR_le j; have hej := he_le j; have hjlt := j.isLt
      have hz : (((m * r' - R j) + (Er - MnegR) : ℕ) : ℤ) = (((Er - e j) + (m - j.val) * r' : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hRle, Nat.cast_sub hMnegR_le, Nat.cast_sub hej, Nat.cast_sub (le_of_lt hjlt)]
        have hRjz : ((R j + MnegR : ℕ) : ℤ) = ((j.val * r' + e j : ℕ) : ℤ) := by exact_mod_cast hRj
        push_cast at hRjz; linarith
      exact_mod_cast hz
    have h2 : (s' + MnegR + MnegS) + (R j + S j) = e j + (f j + s') + j.val * (r' + s') := by
      have hRj : R j + MnegR = j.val * r' + e j := hR_eq j
      have hSj : S j + MnegS = j.val * s' + f j := hS_eq j
      nlinarith
    calc (p₀ : ZMod Psi) ^ (s' + MnegR + MnegS) * (q₀ : ZMod Psi) ^ (Er - MnegR) *
          ((q₀ : ZMod Psi) ^ (m * r' - R j) * (p₀ : ZMod Psi) ^ (R j + S j))
        = (q₀ : ZMod Psi) ^ ((m * r' - R j) + (Er - MnegR)) *
          (p₀ : ZMod Psi) ^ ((s' + MnegR + MnegS) + (R j + S j)) := by
            rw [pow_add, pow_add]; ring
      _ = (q₀ : ZMod Psi) ^ ((Er - e j) + (m - j.val) * r') *
          (p₀ : ZMod Psi) ^ (e j + (f j + s') + j.val * (r' + s')) := by rw [h1, h2]
      _ = (q₀ : ZMod Psi) ^ (Er - e j) * (p₀ : ZMod Psi) ^ e j * (p₀ : ZMod Psi) ^ (f j + s') *
          (q₀ : ZMod Psi) ^ ((m - j.val) * r') * (p₀ : ZMod Psi) ^ (j.val * (r' + s')) := by
            rw [pow_add, pow_add, pow_add]; ring
  -- Simplify second sum by cyclic shift j ↦ (j + 1) % m
  have hsum2 : sc * (∑ j : Fin m, (q₀ : ZMod Psi) ^ (m * r' - R1 j) * (p₀ : ZMod Psi) ^ (R1 j + S j)) =
      ∑ j : Fin m,
        (q₀ : ZMod Psi) ^ (Er - e j) * (p₀ : ZMod Psi) ^ e j *
          (p₀ : ZMod Psi) ^ f ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩ *
          (q₀ : ZMod Psi) ^ ((m - j.val) * r') * (p₀ : ZMod Psi) ^ (j.val * (r' + s')) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => ⟨(j.val + 1) % m, Nat.mod_lt _ hm_pos⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq
      have hval : (j₁.val + 1) % m = (j₂.val + 1) % m := congr_arg Fin.val heq
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      ext
      by_cases h1 : j₁.val + 1 = m <;> by_cases h2 : j₂.val + 1 = m
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · intro j _
      refine ⟨⟨(j.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp
      have hj := j.isLt
      rw [Nat.mod_add_mod]
      have : j.val + m - 1 + 1 = j.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · intro j _
      dsimp only [sc]
      set j' : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ hm_pos⟩
      have hprev : (⟨(j'.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = j := by
        ext; dsimp [j']
        have hj := j.isLt
        by_cases hlast : j.val + 1 = m
        · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hmod : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, show j.val + 1 + m - 1 = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [hprev]
      by_cases hlast : j.val + 1 = m
      · have hmod0 : (j.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
        have hj'0 : j'.val = 0 := hmod0
        have hR0 : R j' = 0 := by dsimp only [R]; simp [hj'0]
        have he0 : e j' = MnegR := by
          have : R j' + MnegR = j'.val * r' + e j' := hR_eq j'
          rw [hR0, hj'0] at this; omega
        have hR1_full : R1 j = m * r' := by
          rw [← hsumR]; dsimp only [R1]
          apply Finset.sum_congr rfl; intro u _
          have := u.isLt; simp [show u.val ≤ j.val by omega]
        have h2 : (s' + MnegR + MnegS) + (R1 j + S j) = m * (r' + s') + (e j' + f j) := by
          have hSj : S j + MnegS = j.val * s' + f j := hS_eq j
          have : (j.val + 1) * s' = m * s' := by rw [hlast]
          rw [hR1_full, he0]; nlinarith
        rw [hR1_full, Nat.sub_self, pow_zero, one_mul, he0, hmod0, Nat.sub_zero, zero_mul, pow_zero, mul_one]
        calc (p₀ : ZMod Psi) ^ (s' + MnegR + MnegS) * (q₀ : ZMod Psi) ^ (Er - MnegR) *
              (p₀ : ZMod Psi) ^ (m * r' + S j)
            = (q₀ : ZMod Psi) ^ (Er - MnegR) *
              (p₀ : ZMod Psi) ^ ((s' + MnegR + MnegS) + (m * r' + S j)) := by
                rw [pow_add]; ring
          _ = (q₀ : ZMod Psi) ^ (Er - MnegR) *
              ((p₀ : ZMod Psi) ^ (m * (r' + s')) * (p₀ : ZMod Psi) ^ (MnegR + f j)) := by
                rw [← hR1_full, h2, he0, pow_add]
          _ = (q₀ : ZMod Psi) ^ (Er - MnegR) *
              ((q₀ : ZMod Psi) ^ (m * r') * (p₀ : ZMod Psi) ^ (MnegR + f j)) := by
                have hDp' : (p₀ : ZMod Psi) ^ (m * (r' + s')) = (q₀ : ZMod Psi) ^ (m * r') := by
                  exact_mod_cast hDp
                rw [hDp']
          _ = (q₀ : ZMod Psi) ^ (Er - MnegR) * (p₀ : ZMod Psi) ^ MnegR * (p₀ : ZMod Psi) ^ f j *
              (q₀ : ZMod Psi) ^ (m * r') := by rw [pow_add]; ring
      · have hlt : j.val + 1 < m := by have := j.isLt; omega
        have hj'v : j'.val = j.val + 1 := by dsimp [j']; exact Nat.mod_eq_of_lt hlt
        have hRnext : R j' = R1 j := by
          dsimp only [R, R1]
          apply Finset.sum_congr rfl; intro u _
          simp only [hj'v, Nat.lt_succ_iff]
        have h1 : (m * r' - R1 j) + (Er - MnegR) = (Er - e j') + (m - j'.val) * r' := by
          rw [← hRnext]
          have hRj' := hR_eq j'; have hRle := hR_le j'; have hej' := he_le j'; have hjlt := j'.isLt
          have hz : (((m * r' - R j') + (Er - MnegR) : ℕ) : ℤ) = (((Er - e j') + (m - j'.val) * r' : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hRle, Nat.cast_sub hMnegR_le, Nat.cast_sub hej', Nat.cast_sub (le_of_lt hjlt)]
            have hRjz : ((R j' + MnegR : ℕ) : ℤ) = ((j'.val * r' + e j' : ℕ) : ℤ) := by exact_mod_cast hRj'
            push_cast at hRjz; linarith
          exact_mod_cast hz
        have h2 : (s' + MnegR + MnegS) + (R1 j + S j) = e j' + f j + j'.val * (r' + s') := by
          rw [← hRnext]
          have hRj' : R j' + MnegR = j'.val * r' + e j' := hR_eq j'
          have hSj : S j + MnegS = j.val * s' + f j := hS_eq j
          have : (j.val + 1) * s' = j'.val * s' := by rw [hj'v]
          nlinarith
        calc (p₀ : ZMod Psi) ^ (s' + MnegR + MnegS) * (q₀ : ZMod Psi) ^ (Er - MnegR) *
              ((q₀ : ZMod Psi) ^ (m * r' - R1 j) * (p₀ : ZMod Psi) ^ (R1 j + S j))
            = (q₀ : ZMod Psi) ^ ((m * r' - R1 j) + (Er - MnegR)) *
              (p₀ : ZMod Psi) ^ ((s' + MnegR + MnegS) + (R1 j + S j)) := by
                rw [pow_add, pow_add]; ring
          _ = (q₀ : ZMod Psi) ^ ((Er - e j') + (m - j'.val) * r') *
              (p₀ : ZMod Psi) ^ (e j' + f j + j'.val * (r' + s')) := by rw [h1, h2]
          _ = (q₀ : ZMod Psi) ^ (Er - e j') * (p₀ : ZMod Psi) ^ e j' * (p₀ : ZMod Psi) ^ f j *
              (q₀ : ZMod Psi) ^ ((m - j'.val) * r') * (p₀ : ZMod Psi) ^ (j'.val * (r' + s')) := by
                rw [pow_add, pow_add, pow_add]; ring
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib] at hsc_zero
  rw [← hsc_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hle_p : p₀ ^ f ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩ ≤ p₀ ^ (f j + s') :=
    Nat.pow_le_pow_right (by omega) (hf_step j)
  push_cast [Nat.cast_sub hle_p]
  ring

/-- **Grand Unification: Universal Prime-Power `(p₀, q₀)`-Collatz General (Simultaneously Unequal-Valley
    AND Unequal-Jump) `m`-Circuit Unconditional Exclusion:**
    For EVERY coprime pair `2 ≤ p₀ < q₀` (no `q₀ < p₀²` needed!),
    EVERY prime power `m = p^a` (`p` prime, `a ≥ 1`, `L = p^(a - 1)`, `d = φ(m) = (p - 1) * L`),
    EVERY `r', s' ≥ 1` with `q₀^r' < p₀^(r' + s')`, and EVERY valley-length vector `rv : Fin (p^a) → ℕ`
    (`∑ rv = p^a * r'`) and positive jump-excess vector `sv : Fin (p^a) → ℕ` (`∑ sv = p^a * s'`, `sv j ≥ 1`)
    such that `j ↦ rv j + sv ((j - 1) % p^a)` is NOT `L`-periodic and the cumulative deviation spreads
    `(Er, Es)` satisfy the 2D polytope inequality
      `(4 * d)^d * q₀^(2 * d * Er) * p₀^(2 * d * Es) ≤ p₀^(2 * d * r')`,
    NO positive integer `(p₀, q₀)`-Collatz cycle exists (zero Baker, zero Rhin, zero computation!). -/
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
  have _ := hr'
  have _ := hs'
  have hp2 : 2 ≤ p := hp.two_le
  have hq₀ : 0 < q₀ := by omega
  set L : ℕ := p ^ (a - 1)
  set d : ℕ := (p - 1) * L
  have hL : 1 ≤ L := Nat.one_le_pow _ _ hp.pos
  have hd : 1 ≤ d := Nat.mul_pos (by omega) hL
  have hm_eq : p * L = p ^ a := by
    dsimp only [L]
    have ha_eq : (a - 1) + 1 = a := by omega
    rw [← pow_succ', ha_eq]
  have hm_pos : 0 < p ^ a := pow_pos hp.pos a
  have hd_add : d + L = p ^ a := by
    have : (p - 1) * L + L = p * L := by
      calc (p - 1) * L + L = (p - 1 + 1) * L := by ring
        _ = p * L := by rw [Nat.sub_add_cancel (by omega)]
    rw [← hm_eq]; exact this
  -- Step 1: Cyclotomic factor Psi ∣ D, coprime to p₀ and q₀, with Y^d < Psi
  set X : ℕ := q₀ ^ r'
  set Y : ℕ := p₀ ^ (r' + s')
  set XL : ℕ := X ^ L
  set YL : ℕ := Y ^ L
  set Psi : ℕ := ∑ u : Fin p, YL ^ (p - 1 - u.val) * XL ^ u.val
  have hXL_lt_YL : XL < YL := Nat.pow_lt_pow_left hqp (by omega)
  have hPsi_mul : (YL - XL) * Psi = p₀ ^ (p ^ a * (r' + s')) - q₀ ^ (p ^ a * r') := by
    have hgeom : (YL - XL : ℤ) * (Psi : ℤ) = (YL : ℤ) ^ p - (XL : ℤ) ^ p := by
      dsimp only [Psi]; push_cast
      rw [Finset.mul_sum]
      have hterm : ∀ u : Fin p,
          ((YL : ℤ) - (XL : ℤ)) * ((YL : ℤ) ^ (p - 1 - u.val) * (XL : ℤ) ^ u.val) =
            (YL : ℤ) ^ (p - u.val) * (XL : ℤ) ^ u.val -
            (YL : ℤ) ^ (p - 1 - u.val) * (XL : ℤ) ^ (u.val + 1) := by
        intro u
        have h1 : p - u.val = (p - 1 - u.val) + 1 := by have := u.isLt; omega
        rw [h1, pow_succ, pow_succ]; ring
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range
        (fun u => (YL : ℤ) ^ (p - u) * (XL : ℤ) ^ u - (YL : ℤ) ^ (p - 1 - u) * (XL : ℤ) ^ (u + 1)) p]
      have htel : ∀ k : ℕ, k ≤ p →
          ∑ u ∈ Finset.range k,
            ((YL : ℤ) ^ (p - u) * (XL : ℤ) ^ u - (YL : ℤ) ^ (p - 1 - u) * (XL : ℤ) ^ (u + 1)) =
            (YL : ℤ) ^ p - (YL : ℤ) ^ (p - k) * (XL : ℤ) ^ k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (by omega)]
          have hsub : p - 1 - k = p - (k + 1) := by omega
          rw [hsub]; ring
      rw [htel p (le_refl p)]; simp
    have hYLp : YL ^ p = p₀ ^ (p ^ a * (r' + s')) := by
      dsimp only [YL, Y]; rw [← pow_mul, ← pow_mul, ← hm_eq]; congr 1; ring
    have hXLp : XL ^ p = q₀ ^ (p ^ a * r') := by
      dsimp only [XL, X]; rw [← pow_mul, ← pow_mul, ← hm_eq]; congr 1; ring
    have hle1 : XL ≤ YL := le_of_lt hXL_lt_YL
    have hle2 : q₀ ^ (p ^ a * r') ≤ p₀ ^ (p ^ a * (r' + s')) := by
      rw [← hXLp, ← hYLp]; exact Nat.pow_le_pow_left hle1 p
    have hz : (((YL - XL) * Psi : ℕ) : ℤ) = ((p₀ ^ (p ^ a * (r' + s')) - q₀ ^ (p ^ a * r') : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_sub hle2, hgeom, ← hYLp, ← hXLp]; push_cast; rfl
    exact_mod_cast hz
  have hPsi_dvd : Psi ∣ p₀ ^ (p ^ a * (r' + s')) - q₀ ^ (p ^ a * r') := ⟨YL - XL, by rw [mul_comm Psi, hPsi_mul]⟩
  have hPsi_cop_q0 : Nat.Coprime Psi q₀ := by
    have hp_eq : (p - 1) + 1 = p := by omega
    have hsplit : Psi = YL ^ (p - 1) + ∑ u : Fin (p - 1), YL ^ (p - 1 - (u.val + 1)) * XL ^ (u.val + 1) := by
      dsimp only [Psi]
      have h1 : ∑ u : Fin p, YL ^ (p - 1 - u.val) * XL ^ u.val =
          ∑ u : Fin ((p - 1) + 1), YL ^ (p - 1 - u.val) * XL ^ u.val :=
        Finset.sum_equiv (finCongr hp_eq.symm) (fun _ => by simp) (fun _ _ => by simp)
      rw [h1, Fin.sum_univ_succ]; simp
    have hq0_dvd_rest : q₀ ∣ ∑ u : Fin (p - 1), YL ^ (p - 1 - (u.val + 1)) * XL ^ (u.val + 1) := by
      apply Finset.dvd_sum; intro u _
      have h1 : q₀ ∣ XL := by
        dsimp only [XL, X]; rw [← pow_mul]
        exact dvd_pow_self q₀ (by positivity : r' * L ≠ 0)
      exact dvd_mul_of_dvd_right (dvd_pow h1 (by omega : u.val + 1 ≠ 0)) _
    have hcop_first : Nat.Coprime (YL ^ (p - 1)) q₀ := by
      dsimp only [YL, Y]
      exact ((hcop.pow_left (r' + s')).pow_left L).pow_left (p - 1)
    rw [hsplit]
    rcases hq0_dvd_rest with ⟨t, ht⟩
    rw [ht, Nat.coprime_add_mul_left_left]
    exact hcop_first
  have hYd_lt_Psi : Y ^ d < Psi := by
    have h0 : Y ^ d = YL ^ (p - 1 - (⟨0, by omega⟩ : Fin p).val) * XL ^ (⟨0, by omega⟩ : Fin p).val := by
      dsimp only [YL, Y, d]; simp only [Nat.sub_zero, pow_zero, mul_one]
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hlast_pos : 0 < YL ^ (p - 1 - (⟨p - 1, by omega⟩ : Fin p).val) * XL ^ (⟨p - 1, by omega⟩ : Fin p).val := by
      dsimp only [XL, X]; positivity
    have hne : (⟨0, by omega⟩ : Fin p) ≠ ⟨p - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hpair : Y ^ d + YL ^ (p - 1 - (⟨p - 1, by omega⟩ : Fin p).val) * XL ^ (⟨p - 1, by omega⟩ : Fin p).val ≤ Psi := by
      rw [h0]
      have hle := Finset.sum_le_sum_of_subset
        (f := fun u : Fin p => YL ^ (p - 1 - u.val) * XL ^ u.val)
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨p - 1, by omega⟩} : Finset (Fin p)))
      rw [Finset.sum_pair hne] at hle
      exact hle
    omega
  intro hD_dvd
  have hPsi_dvd_Bnum := dvd_trans hPsi_dvd hD_dvd
  -- Step 2: Cumulative deviations delta (valleys) and eta (jumps)
  set delta : Fin (p ^ a) → ℤ := fun j =>
    ∑ u : Fin (p ^ a), if u.val < j.val then ((rv u : ℤ) - (r' : ℤ)) else 0
  set eta : Fin (p ^ a) → ℤ := fun j =>
    ∑ u : Fin (p ^ a), if u.val < j.val then ((sv u : ℤ) - (s' : ℤ)) else 0
  have hdelta0 : delta ⟨0, hm_pos⟩ = 0 := by dsimp only [delta]; simp
  have heta0 : eta ⟨0, hm_pos⟩ = 0 := by dsimp only [eta]; simp
  obtain ⟨jminR, _, hjminR⟩ := Finset.exists_min_image Finset.univ delta ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  obtain ⟨jminS, _, hjminS⟩ := Finset.exists_min_image Finset.univ eta ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  set dminR : ℤ := delta jminR
  set dminS : ℤ := eta jminS
  have hdminR_le : ∀ j : Fin (p ^ a), dminR ≤ delta j := fun j => hjminR j (Finset.mem_univ j)
  have hdminS_le : ∀ j : Fin (p ^ a), dminS ≤ eta j := fun j => hjminS j (Finset.mem_univ j)
  have hdminR_nonpos : dminR ≤ 0 := by rw [← hdelta0]; exact hdminR_le ⟨0, hm_pos⟩
  have hdminS_nonpos : dminS ≤ 0 := by rw [← heta0]; exact hdminS_le ⟨0, hm_pos⟩
  set MnegR : ℕ := (-dminR).toNat
  set MnegS : ℕ := (-dminS).toNat
  have hMnegR_eq : (MnegR : ℤ) = -dminR := Int.toNat_of_nonneg (by omega)
  have hMnegS_eq : (MnegS : ℤ) = -dminS := Int.toNat_of_nonneg (by omega)
  have hMnegR_le : MnegR ≤ Er := by
    have h1 : delta ⟨0, hm_pos⟩ - delta jminR ≤ (Er : ℤ) := hspreadR ⟨0, hm_pos⟩ jminR
    rw [hdelta0] at h1; omega
  set e : Fin (p ^ a) → ℕ := fun j => (delta j - dminR).toNat
  set f : Fin (p ^ a) → ℕ := fun j => (eta j - dminS).toNat
  have he_cast : ∀ j : Fin (p ^ a), (e j : ℤ) = delta j - dminR := fun j =>
    Int.toNat_of_nonneg (by linarith [hdminR_le j])
  have hf_cast : ∀ j : Fin (p ^ a), (f j : ℤ) = eta j - dminS := fun j =>
    Int.toNat_of_nonneg (by linarith [hdminS_le j])
  have he_le : ∀ j : Fin (p ^ a), e j ≤ Er := fun j => by
    have h1 := hspreadR j jminR
    have h2 := he_cast j; dsimp only [delta, dminR] at h2; omega
  have hf_le : ∀ j : Fin (p ^ a), f j ≤ Es := fun j => by
    have h1 := hspreadS j jminS
    have h2 := hf_cast j; dsimp only [eta, dminS] at h2; omega
  have hcard_lt : ∀ j : Fin (p ^ a),
      (Finset.univ.filter (fun u : Fin (p ^ a) => u.val < j.val)).card = j.val := by
    intro j
    refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_ |> Eq.trans <| Finset.card_range j.val
    · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ h; exact Fin.ext h
    · intro b hb
      have hlt : b < j.val := Finset.mem_range.mp hb
      exact ⟨⟨b, lt_trans hlt j.isLt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt, rfl⟩
  have hR_eq : ∀ j : Fin (p ^ a), (∑ u : Fin (p ^ a), if u.val < j.val then rv u else 0) + MnegR = j.val * r' + e j := by
    intro j
    have hz : (((∑ u : Fin (p ^ a), if u.val < j.val then rv u else 0) + MnegR : ℕ) : ℤ) = ((j.val * r' + e j : ℕ) : ℤ) := by
      have hcard : (∑ u : Fin (p ^ a), if u.val < j.val then (r' : ℤ) else 0) = (j.val : ℤ) * (r' : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt j]
      have hsub : delta j = ((∑ u : Fin (p ^ a), if u.val < j.val then rv u else 0 : ℕ) : ℤ) - (j.val : ℤ) * (r' : ℤ) := by
        rw [← hcard]; dsimp only [delta]; push_cast
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
      push_cast at hsub ⊢; linarith [he_cast j, hMnegR_eq]
    exact_mod_cast hz
  have hS_eq : ∀ j : Fin (p ^ a), (∑ u : Fin (p ^ a), if u.val < j.val then sv u else 0) + MnegS = j.val * s' + f j := by
    intro j
    have hz : (((∑ u : Fin (p ^ a), if u.val < j.val then sv u else 0) + MnegS : ℕ) : ℤ) = ((j.val * s' + f j : ℕ) : ℤ) := by
      have hcard : (∑ u : Fin (p ^ a), if u.val < j.val then (s' : ℤ) else 0) = (j.val : ℤ) * (s' : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt j]
      have hsub : eta j = ((∑ u : Fin (p ^ a), if u.val < j.val then sv u else 0 : ℕ) : ℤ) - (j.val : ℤ) * (s' : ℤ) := by
        rw [← hcard]; dsimp only [eta]; push_cast
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
      push_cast at hsub ⊢; linarith [hf_cast j, hMnegS_eq]
    exact_mod_cast hz
  have hstep_gen : ∀ (v : Fin (p ^ a) → ℕ) (mean : ℕ),
      (∑ i : Fin (p ^ a), v i = p ^ a * mean) →
      ∀ j : Fin (p ^ a),
        (∑ u : Fin (p ^ a), if u.val < (j.val + 1) % p ^ a then ((v u : ℤ) - (mean : ℤ)) else 0) -
        (∑ u : Fin (p ^ a), if u.val < j.val then ((v u : ℤ) - (mean : ℤ)) else 0) =
          (v j : ℤ) - (mean : ℤ) := by
    intro v mean hsumv j
    by_cases hlast : j.val + 1 = p ^ a
    · have hmod0 : (j.val + 1) % p ^ a = 0 := by rw [hlast, Nat.mod_self]
      have hsum_zero : ∑ u : Fin (p ^ a), ((v u : ℤ) - (mean : ℤ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : (∑ u : Fin (p ^ a), (v u : ℤ)) = ((p ^ a * mean : ℕ) : ℤ) := by exact_mod_cast hsumv
        rw [this]; push_cast; ring
      have hsplit : ∑ u : Fin (p ^ a), ((v u : ℤ) - (mean : ℤ)) =
          (∑ u : Fin (p ^ a), if u.val < j.val then ((v u : ℤ) - (mean : ℤ)) else 0) + ((v j : ℤ) - (mean : ℤ)) := by
        have hj_ite : (v j : ℤ) - (mean : ℤ) =
            ∑ u : Fin (p ^ a), if u = j then (v u : ℤ) - (mean : ℤ) else 0 := by
          rw [Finset.sum_ite_eq']; simp
        rw [hj_ite, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        have hu := u.isLt
        by_cases hlt : u.val < j.val
        · have hne : u ≠ j := fun h => by subst h; omega
          simp [hlt, hne]
        · have heq : u = j := Fin.ext (by omega)
          simp [heq]
      simp only [hmod0, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      linarith
    · have hlt : j.val + 1 < p ^ a := by have := j.isLt; omega
      have hmod : (j.val + 1) % p ^ a = j.val + 1 := Nat.mod_eq_of_lt hlt
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ u : Fin (p ^ a),
          (if u.val < (j.val + 1) % p ^ a then (v u : ℤ) - (mean : ℤ) else 0) -
          (if u.val < j.val then (v u : ℤ) - (mean : ℤ) else 0) =
          if u = j then (v u : ℤ) - (mean : ℤ) else 0 := by
        intro u; rw [hmod]
        by_cases h1 : u.val < j.val
        · have h2 : u.val < j.val + 1 := by omega
          have hne : u ≠ j := fun h => by subst h; omega
          simp [h1, h2, hne]
        · by_cases h2 : u = j
          · subst h2; simp
          · have h3 : ¬ u.val < j.val + 1 := by
              intro hlt'; apply h2; ext; omega
            simp [h1, h2, h3]
      simp_rw [hterm]; rw [Finset.sum_ite_eq']; simp
  have hf_prev_eq : ∀ j : Fin (p ^ a),
      f j + s' = f ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ +
        sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ := by
    intro j
    set jp : Fin (p ^ a) := ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩
    have hsucc : (jp.val + 1) % p ^ a = j.val := by
      dsimp [jp]; have hj := j.isLt
      rw [Nat.mod_add_mod, show j.val + p ^ a - 1 + 1 = j.val + p ^ a by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hst := hstep_gen sv s' hsumS jp
    simp only [hsucc] at hst
    have h1 := hf_cast j; have h2 := hf_cast jp
    have hz : ((f j + s' : ℕ) : ℤ) = ((f jp + sv jp : ℕ) : ℤ) := by
      push_cast; dsimp only [eta] at h1 h2; linarith
    exact_mod_cast hz
  -- Step 3: Weights w_j, reduced polynomial coefficients c_k, and p₀-adic non-vanishing
  set w : Fin (p ^ a) → ℕ := fun j =>
    q₀ ^ (Er - e j) * p₀ ^ e j *
      (p₀ ^ (f j + s') - p₀ ^ f ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩)
  set c : Fin d → ℤ := fun k =>
    (w ⟨k.val, lt_trans k.isLt (by omega)⟩ : ℤ) -
    (w ⟨d + k.val % L, by have := Nat.mod_lt k.val hL; omega⟩ : ℤ)
  have hc_ne : ∃ k : Fin d, c k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hw_eq : ∀ j : Fin (p ^ a),
        w j = w ⟨d + j.val % L, by have := Nat.mod_lt j.val hL; omega⟩ := by
      intro j
      by_cases hlt : j.val < d
      · have hck : c ⟨j.val, hlt⟩ = 0 := hall ⟨j.val, hlt⟩
        dsimp only [c] at hck
        exact_mod_cast sub_eq_zero.mp hck
      · have hge : d ≤ j.val := by omega
        have hmod : d + j.val % L = j.val := by
          have h1 : j.val - d < L := by have := j.isLt; omega
          have h2 : j.val = (p - 1) * L + (j.val - d) := by omega
          have h3 : j.val % L = j.val - d := by
            conv_lhs => rw [h2]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1]
          omega
        congr 1; exact Fin.ext hmod.symm
    -- Extract p₀-adic valuation u_j = e_j + f_{(j-1)%m}
    have hw_factor : ∀ j : Fin (p ^ a),
        w j = p₀ ^ (e j + f ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩) *
          (q₀ ^ (Er - e j) * (p₀ ^ sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ - 1)) := by
      intro j
      set jp : Fin (p ^ a) := ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩
      dsimp only [w]
      rw [hf_prev_eq j, pow_add, ← Nat.mul_sub_one, pow_add]; ring
    have hcop_M : ∀ j : Fin (p ^ a),
        Nat.Coprime p₀ (q₀ ^ (Er - e j) * (p₀ ^ sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ - 1)) := by
      intro j
      apply Nat.Coprime.mul_right (hcop.pow_right _)
      have hsv1 : 1 ≤ sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ := hsv_pos _
      have hpow_ge : 1 ≤ p₀ ^ sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ :=
        Nat.one_le_pow _ _ (by omega)
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have h1 : Nat.gcd p₀ (p₀ ^ sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ - 1) ∣ p₀ ^ sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ :=
        dvd_trans (Nat.gcd_dvd_left _ _) (dvd_pow_self p₀ (by omega))
      have h2 := Nat.gcd_dvd_right p₀ (p₀ ^ sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ - 1)
      have hsub := Nat.dvd_sub h1 h2
      rwa [Nat.sub_sub_self hpow_ge] at hsub
    have hu_per : ∀ j : Fin (p ^ a),
        e ⟨(j.val + L) % p ^ a, Nat.mod_lt _ hm_pos⟩ +
          f ⟨((j.val + L) % p ^ a + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ =
        e j + f ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ := by
      intro j
      set jL : Fin (p ^ a) := ⟨(j.val + L) % p ^ a, Nat.mod_lt _ hm_pos⟩
      have hmodL : jL.val % L = j.val % L := by
        dsimp [jL]
        have hdvdL : L ∣ p ^ a := ⟨p, by rw [mul_comm, hm_eq]⟩
        rw [Nat.mod_mod_of_dvd _ hdvdL, Nat.add_mod_right]
      have hw1 := hw_eq j
      have hw2 := hw_eq jL
      have hidx : (⟨d + jL.val % L, by have := Nat.mod_lt jL.val hL; omega⟩ : Fin (p ^ a)) =
          ⟨d + j.val % L, by have := Nat.mod_lt j.val hL; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hw2
      have hw_same : w jL = w j := hw2.trans hw1.symm
      rw [hw_factor jL, hw_factor j] at hw_same
      exact grandUnif_p0_val_eq hp₀ (hcop_M jL) (hcop_M j) hw_same
    -- First difference of u_j = e_j + f_{(j-1)%m} is (rv j + sv ((j-1)%m)) - (r' + s')
    rcases hnonper with ⟨j₀, hj₀⟩
    apply hj₀
    set j₀' : Fin (p ^ a) := ⟨(j₀.val + 1) % p ^ a, Nat.mod_lt _ hm_pos⟩
    set jL : Fin (p ^ a) := ⟨(j₀.val + L) % p ^ a, Nat.mod_lt _ hm_pos⟩
    set jL' : Fin (p ^ a) := ⟨(jL.val + 1) % p ^ a, Nat.mod_lt _ hm_pos⟩
    have hdiff : ∀ j : Fin (p ^ a),
        ((e ⟨(j.val + 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ + f j : ℕ) : ℤ) -
        ((e j + f ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : ℕ) : ℤ) =
          ((rv j + sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : ℕ) : ℤ) - ((r' + s' : ℕ) : ℤ) := by
      intro j
      have hr_st := hstep_gen rv r' hsumR j
      have hs_st := hf_prev_eq j
      have he1 := he_cast ⟨(j.val + 1) % p ^ a, Nat.mod_lt _ hm_pos⟩
      have he0 := he_cast j
      push_cast
      dsimp only [delta] at he1 he0
      have hsz : ((f j + s' : ℕ) : ℤ) = ((f ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ +
          sv ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : ℕ) : ℤ) := by exact_mod_cast hs_st
      push_cast at hsz
      linarith
    have hd0 := hdiff j₀
    have hdL := hdiff jL
    have hu0 := hu_per j₀
    have hu1 := hu_per j₀'
    have hjL'_eq : (⟨(j₀'.val + L) % p ^ a, Nat.mod_lt _ hm_pos⟩ : Fin (p ^ a)) = jL' := by
      ext; dsimp [j₀', jL, jL']; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    have hj0_prev : (⟨(j₀'.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : Fin (p ^ a)) = j₀ := by
      ext; dsimp [j₀']; have hj := j₀.isLt
      by_cases hlast : j₀.val + 1 = p ^ a
      · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hmod : (j₀.val + 1) % p ^ a = j₀.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show j₀.val + 1 + p ^ a - 1 = j₀.val + p ^ a by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hjL_prev : (⟨(jL'.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : Fin (p ^ a)) = jL := by
      ext; dsimp [jL']; have hj := jL.isLt
      by_cases hlast : jL.val + 1 = p ^ a
      · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hmod : (jL.val + 1) % p ^ a = jL.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show jL.val + 1 + p ^ a - 1 = jL.val + p ^ a by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hprev_L : (⟨(jL.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : Fin (p ^ a)) =
        ⟨(j₀.val + L + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ := by
      ext; dsimp [jL]
      have h1 : (j₀.val + L) % p ^ a + p ^ a - 1 = (j₀.val + L) % p ^ a + (p ^ a - 1) :=
        Nat.add_sub_assoc hm_pos _
      have h2 : j₀.val + L + p ^ a - 1 = (j₀.val + L) + (p ^ a - 1) :=
        Nat.add_sub_assoc hm_pos _
      rw [h1, h2, Nat.mod_add_mod]
    have hu1' : e jL' + f jL = e j₀' + f j₀ := by
      have h := hu1
      change e ⟨(j₀'.val + L) % p ^ a, Nat.mod_lt _ hm_pos⟩ +
          f ⟨((⟨(j₀'.val + L) % p ^ a, Nat.mod_lt _ hm_pos⟩ : Fin (p ^ a)).val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ =
        e j₀' + f ⟨(j₀'.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ at h
      rw [hjL'_eq, hjL_prev, hj0_prev] at h
      exact h
    have hu0z : ((e jL + f ⟨(jL.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : ℕ) : ℤ) =
        ((e j₀ + f ⟨(j₀.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : ℕ) : ℤ) := by exact_mod_cast hu0
    have hu1z : ((e jL' + f jL : ℕ) : ℤ) = ((e j₀' + f j₀ : ℕ) : ℤ) := by exact_mod_cast hu1'
    have heq_z : ((rv jL + sv ⟨(jL.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : ℕ) : ℤ) =
        ((rv j₀ + sv ⟨(j₀.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ : ℕ) : ℤ) := by
      dsimp only [j₀', jL'] at hu1z; linarith
    have heq_nat : rv jL + sv ⟨(jL.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ =
        rv j₀ + sv ⟨(j₀.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ := by exact_mod_cast heq_z
    rw [hprev_L] at heq_nat
    exact heq_nat
  -- Step 4: N2 = |det(∑ c_k C^k)| > 0 and Psi ∣ N2 DIRECTLY (no g1 split!)
  set C : Matrix (Fin d) (Fin d) ℤ := companionPrimePow p L
  set A : Matrix (Fin d) (Fin d) ℤ := ∑ k : Fin d, c k • C ^ k.val
  have hdet_ne : A.det ≠ 0 := companionPrimePow_poly_det_ne_zero hp ha c hc_ne
  set N2 : ℕ := A.det.natAbs
  have hN2_pos : 0 < N2 := Int.natAbs_pos.mpr hdet_ne
  have hPsi_dvd_N2 : Psi ∣ N2 := by
    have hPsi_cop_X : Nat.Coprime Psi X := hPsi_cop_q0.pow_right r'
    set t : ZMod Psi := (Y : ZMod Psi) * (X : ZMod Psi)⁻¹
    have hX_mul_inv : (X : ZMod Psi) * (X : ZMod Psi)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit (X : ZMod Psi) ((ZMod.isUnit_iff_coprime X Psi).mpr hPsi_cop_X.symm)
    have ht_X : t * (X : ZMod Psi) = (Y : ZMod Psi) := by
      dsimp only [t]; rw [mul_assoc, mul_comm (X : ZMod Psi)⁻¹, hX_mul_inv, mul_one]
    have ht_cyclo : ∑ u : Fin p, t ^ (u.val * L) = 0 := by
      have hPsi_zero : (Psi : ZMod Psi) = 0 := (ZMod.natCast_eq_zero_iff Psi Psi).mpr (dvd_refl Psi)
      have hmul : (X : ZMod Psi) ^ d * (∑ u : Fin p, t ^ (u.val * L)) = (Psi : ZMod Psi) := by
        rw [Finset.mul_sum]
        dsimp only [Psi]; push_cast
        set rev : Fin p ≃ Fin p := Fin.revPerm
        rw [← Equiv.sum_comp rev (fun u : Fin p => (YL : ZMod Psi) ^ (p - 1 - u.val) * (XL : ZMod Psi) ^ u.val)]
        apply Finset.sum_congr rfl; intro u _
        dsimp only [YL, XL, rev, d]
        simp only [Fin.revPerm_apply, Fin.val_rev]; push_cast
        have hsub : p - 1 - (p - (u.val + 1)) = u.val := by have := u.isLt; omega
        have hsub2 : p - (u.val + 1) = p - 1 - u.val := by have := u.isLt; omega
        rw [hsub, hsub2]
        rw [← pow_mul (Y : ZMod Psi), ← pow_mul (X : ZMod Psi)]
        have hsplit_X : (p - 1) * L = u.val * L + (p - 1 - u.val) * L := by
          rw [← add_mul, Nat.add_sub_cancel' (by have := u.isLt; omega)]
        rw [hsplit_X, pow_add, mul_right_comm, ← mul_pow, mul_comm (X : ZMod Psi) t, ht_X,
          mul_comm L (p - 1 - u.val), mul_comm L u.val]
      rw [hPsi_zero] at hmul
      have hinv := congr_arg ((X : ZMod Psi)⁻¹ ^ d * ·) hmul
      rw [mul_zero, ← mul_assoc, ← mul_pow, mul_comm _ (X : ZMod Psi), hX_mul_inv, one_pow, one_mul] at hinv
      exact hinv
    have hleD : q₀ ^ (p ^ a * r') ≤ p₀ ^ (p ^ a * (r' + s')) := by
      have h1 : XL ^ p = q₀ ^ (p ^ a * r') := by
        dsimp only [XL, X]; rw [← pow_mul, ← pow_mul, ← hm_eq]; congr 1; ring
      have h2 : YL ^ p = p₀ ^ (p ^ a * (r' + s')) := by
        dsimp only [YL, Y]; rw [← pow_mul, ← pow_mul, ← hm_eq]; congr 1; ring
      rw [← h1, ← h2]; exact Nat.pow_le_pow_left (le_of_lt hXL_lt_YL) p
    have hf_step : ∀ j : Fin (p ^ a), f ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ ≤ f j + s' := fun j => by
      rw [hf_prev_eq j]; omega
    have htel := grandUnif_telescoping_eval hp₀ hpq hm_pos hleD rv sv hsumR
      hPsi_dvd hPsi_dvd_Bnum e f hMnegR_le he_le hR_eq hS_eq hf_step
    have hF_t : ∑ j : Fin (p ^ a), (w j : ZMod Psi) * t ^ j.val = 0 := by
      have hmul : (X : ZMod Psi) ^ (p ^ a) * ∑ j : Fin (p ^ a), (w j : ZMod Psi) * t ^ j.val = 0 := by
        rw [Finset.mul_sum, ← htel]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [w]
        have hX_split : (X : ZMod Psi) ^ (p ^ a) * t ^ j.val =
            (X : ZMod Psi) ^ (p ^ a - j.val) * (Y : ZMod Psi) ^ j.val := by
          have hsub : p ^ a = (p ^ a - j.val) + j.val := by have := j.isLt; omega
          conv_lhs => arg 1; rw [hsub, pow_add]
          rw [mul_assoc, ← mul_pow, mul_comm (X : ZMod Psi) t, ht_X]
        rw [mul_left_comm ((X : ZMod Psi) ^ (p ^ a)), hX_split]
        dsimp only [X, Y]; push_cast
        rw [← pow_mul, ← pow_mul, mul_comm r' (p ^ a - j.val), mul_comm (r' + s') j.val]; ring
      have hinv := congr_arg ((X : ZMod Psi)⁻¹ ^ (p ^ a) * ·) hmul
      rw [mul_zero, ← mul_assoc, ← mul_pow, mul_comm _ (X : ZMod Psi), hX_mul_inv, one_pow, one_mul] at hinv
      exact hinv
    have ht_poly : ∑ k : Fin d, (c k : ZMod Psi) * t ^ k.val = 0 := by
      have hsub_zero :
          ∑ v : Fin L,
            ((w ⟨d + v.val, by have := v.isLt; omega⟩ : ZMod Psi) * t ^ v.val) *
              (∑ u : Fin p, t ^ (u.val * L)) = 0 := by
        simp [ht_cyclo]
      have hsub_expand :
          ∑ v : Fin L,
            ((w ⟨d + v.val, by have := v.isLt; omega⟩ : ZMod Psi) * t ^ v.val) *
              (∑ u : Fin p, t ^ (u.val * L)) =
          ∑ j : Fin (p ^ a),
            (w ⟨d + j.val % L, by have := Nat.mod_lt j.val hL; omega⟩ : ZMod Psi) * t ^ j.val :=
        equalJumpDual_sum_expand hp2 hL hm_eq (fun j => (w j : ZMod Psi)) t
      have hcomb : ∑ j : Fin (p ^ a),
          ((w j : ZMod Psi) -
            (w ⟨d + j.val % L, by have := Nat.mod_lt j.val hL; omega⟩ : ZMod Psi)) * t ^ j.val = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [hF_t, ← hsub_expand, hsub_zero, sub_self]
      have hdrop : ∑ j : Fin (p ^ a),
          ((w j : ZMod Psi) -
            (w ⟨d + j.val % L, by have := Nat.mod_lt j.val hL; omega⟩ : ZMod Psi)) * t ^ j.val =
          ∑ k : Fin d, (c k : ZMod Psi) * t ^ k.val := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (p ^ a) => j.val < d)]
        have hhi_zero : ∑ j ∈ Finset.univ.filter (fun j : Fin (p ^ a) => ¬ j.val < d),
            ((w j : ZMod Psi) -
              (w ⟨d + j.val % L, by have := Nat.mod_lt j.val hL; omega⟩ : ZMod Psi)) * t ^ j.val = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hge : d ≤ j.val := by have := (Finset.mem_filter.mp hj).2; omega
          have hmod : d + j.val % L = j.val := by
            have h1 : j.val - d < L := by have := j.isLt; omega
            have h2 : j.val = (p - 1) * L + (j.val - d) := by omega
            have h3 : j.val % L = j.val - d := by
              conv_lhs => rw [h2]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1]
            omega
          have hidx : (⟨d + j.val % L, by have := Nat.mod_lt j.val hL; omega⟩ : Fin (p ^ a)) = j :=
            Fin.ext hmod
          rw [hidx, sub_self, zero_mul]
        rw [hhi_zero, add_zero]
        refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ heq; exact Fin.ext (congr_arg (fun x : Fin d => x.val) heq)
        · intro k _
          refine ⟨⟨k.val, lt_trans k.isLt (by omega)⟩, by simp [k.isLt], by ext; rfl⟩
        · intro j hj
          dsimp only [c]; push_cast; rfl
      rw [← hdrop, hcomb]
    have hdvd_int := companionPrimePow_poly_det_dvd hp2 hL c t ht_cyclo ht_poly
    exact Int.natCast_dvd.mp hdvd_int
  -- Step 5: Hadamard bound with exact cancellation of p₀^(2*d*s')
  have hc_bound : ∀ k : Fin d, |c k| ≤ ((q₀ ^ Er * p₀ ^ (Es + s') : ℕ) : ℤ) := by
    intro k
    have hw_le : ∀ j : Fin (p ^ a), w j ≤ q₀ ^ Er * p₀ ^ (Es + s') := by
      intro j
      dsimp only [w]
      have h1 : q₀ ^ (Er - e j) * p₀ ^ e j ≤ q₀ ^ Er := by
        calc q₀ ^ (Er - e j) * p₀ ^ e j ≤ q₀ ^ (Er - e j) * q₀ ^ e j :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hpq) _)
          _ = q₀ ^ ((Er - e j) + e j) := (pow_add q₀ _ _).symm
          _ = q₀ ^ Er := by rw [Nat.sub_add_cancel (he_le j)]
      have h2 : p₀ ^ (f j + s') - p₀ ^ f ⟨(j.val + p ^ a - 1) % p ^ a, Nat.mod_lt _ hm_pos⟩ ≤ p₀ ^ (Es + s') :=
        le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hf_le j) s'))
      exact Nat.mul_le_mul h1 h2
    have h1 : (w ⟨k.val, lt_trans k.isLt (by omega)⟩ : ℤ) ≤ ((q₀ ^ Er * p₀ ^ (Es + s') : ℕ) : ℤ) :=
      by exact_mod_cast hw_le _
    have h2 : (w ⟨d + k.val % L, by have := Nat.mod_lt k.val hL; omega⟩ : ℤ) ≤ ((q₀ ^ Er * p₀ ^ (Es + s') : ℕ) : ℤ) :=
      by exact_mod_cast hw_le _
    have hp1 : (0 : ℤ) ≤ (w ⟨k.val, lt_trans k.isLt (by omega)⟩ : ℤ) := Nat.cast_nonneg _
    have hp2' : (0 : ℤ) ≤ (w ⟨d + k.val % L, by have := Nat.mod_lt k.val hL; omega⟩ : ℤ) := Nat.cast_nonneg _
    dsimp only [c]
    rw [abs_le]; constructor <;> linarith only [h1, h2, hp1, hp2']
  have hN2_sq : N2 ^ 2 ≤ (4 * d) ^ d * q₀ ^ (2 * d * Er) * p₀ ^ (2 * d * Es) * p₀ ^ (2 * d * s') := by
    have h := companionPrimePow_poly_hadamard_bound hp2 hL c (q₀ ^ Er * p₀ ^ (Es + s')) hc_bound
    have hpow : (q₀ ^ Er * p₀ ^ (Es + s')) ^ (2 * d) =
        q₀ ^ (2 * d * Er) * p₀ ^ (2 * d * Es) * p₀ ^ (2 * d * s') := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm Er, mul_comm (Es + s'), mul_add, pow_add, ← mul_assoc]
    rw [hpow] at h
    calc N2 ^ 2 ≤ (4 * d) ^ d * (q₀ ^ (2 * d * Er) * p₀ ^ (2 * d * Es) * p₀ ^ (2 * d * s')) := h
      _ = (4 * d) ^ d * q₀ ^ (2 * d * Er) * p₀ ^ (2 * d * Es) * p₀ ^ (2 * d * s') := by ring
  have hPsi_le : Psi ≤ N2 := Nat.le_of_dvd hN2_pos hPsi_dvd_N2
  have hYd_lt_N2 : Y ^ d < N2 := lt_of_lt_of_le hYd_lt_Psi hPsi_le
  have hsq_lt : (Y ^ d) ^ 2 < N2 ^ 2 := Nat.pow_lt_pow_left hYd_lt_N2 (by omega)
  have hlhs_eq : (Y ^ d) ^ 2 = p₀ ^ (2 * d * (r' + s')) := by
    dsimp only [Y]; rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hrhs_le : N2 ^ 2 ≤ p₀ ^ (2 * d * (r' + s')) := by
    calc N2 ^ 2 ≤ (4 * d) ^ d * q₀ ^ (2 * d * Er) * p₀ ^ (2 * d * Es) * p₀ ^ (2 * d * s') := hN2_sq
      _ ≤ p₀ ^ (2 * d * r') * p₀ ^ (2 * d * s') := Nat.mul_le_mul_right _ hE
      _ = p₀ ^ (2 * d * (r' + s')) := by rw [← pow_add]; congr 1; ring
  omega

end CollatzAlgebraicCycleObstructions

end
