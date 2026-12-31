module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.SampleMoments
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Almost-balanced activations
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators


variable {I S : Type*} {n : ℕ}

def Match.paid (M : Match I S) (s : S) (u v x y : I → ℝ) : ℝ :=
  ∑ i ∈ M.A, (u i * (x i ^ 2 - y (M.p s i) ^ 2) + v i * x i * y (M.p s i))

variable [Fintype I] [DecidableEq I] (A : Finset I) (p : Equiv.Perm I) (u : I → ℝ) (q : Fin n → ℝ)

private def zz (x : I × Fin n → Bool) : ℝ :=
  ∑ i ∈ A, u i * ((row x (p i) q)^2 - (q ⬝ᵥ q))

private theorem zz_sq (δ : ℝ) (hu : ∀ i ∈ A, |u i| ≤ δ) :
    (𝔼 x, (zz A p u q x)^2) ≤ A.card * (3*δ^2*(q ⬝ᵥ q)^2) := by
  simp_rw [zz, sq (∑ _ ∈ A, _), Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
  suffices h : ∀ i ∈ A, ∀ j ∈ A, (𝔼 x, u i * ((row x (p i) q)^2 - (q ⬝ᵥ q)) *
      (u j * ((row x (p j) q)^2 - (q ⬝ᵥ q)))) ≤
      if i = j then 3*δ^2*(q ⬝ᵥ q)^2 else 0 by
    refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (h i hi)).trans ?_
    simp
  intro i hi j hj
  have hrr (k : I) : (𝔼 x, (row x (p k) q)^2) = q ⬝ᵥ q := by simp [sq, row_two]
  simp_rw [mul_mul_mul_comm (u i) _ (u j), ← Finset.mul_expect,
    sub_mul, mul_sub, Finset.expect_sub_distrib]
  rw [← Finset.expect_mul, hrr, ← Finset.mul_expect, hrr, Fintype.expect_const]
  split
  · rename_i he; subst j
    simp only [← pow_add]
    have hf := row_four (p i) q
    have hui : u i ^ 2 ≤ δ^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hu i hi) 2
    have hd : (∑ k, (q k)^2) = (q ⬝ᵥ q) := by simp [sq,dotProduct]
    rw [hd] at hf
    nlinarith [sq_nonneg (q ⬝ᵥ q)]
  · rename_i hne
    rw [row_sq_sq _ _ (p.injective.ne hne)]
    exact le_of_eq (by ring)

private def mix (ω : Sample I n) : ℝ :=
  ∑ i ∈ A, u i * row ω.1 i q * row ω.2 (p i) q

private theorem mix_sq (δ : ℝ) (hu : ∀ i ∈ A, |u i| ≤ δ) :
    (𝔼 ω, (mix A p u q ω)^2) ≤ A.card * (δ^2*(q ⬝ᵥ q)^2) := by
  simp_rw [mix, sq (∑ _ ∈ A, _), Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
  suffices h : ∀ i ∈ A, ∀ j ∈ A, (𝔼 ω : Sample I n,
      u i * row ω.1 i q * row ω.2 (p i) q *
      (u j * row ω.1 j q * row ω.2 (p j) q)) ≤
      if i = j then δ^2*(q ⬝ᵥ q)^2 else 0 by
    refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (h i hi)).trans ?_
    simp
  intro i hi j hj
  rw [expect_sample]
  simp_rw [mul_mul_mul_comm (u i * _) _ (u j * _), mul_mul_mul_comm (u i) _ (u j),
    ← Finset.expect_mul, ← Finset.mul_expect, row_two]
  split
  · rename_i he; subst j
    simp
    rw [mul_assoc, ← sq, ← sq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hu i hi) 2
  · simp

namespace Match



/-- Error of approximate charge, in mean square. Use with a target sign `b=±1`. -/
theorem paid_charge_sq (M : Match I S) (s : S) (h : M.A.Nonempty) (b : ℝ)
    (u v : I → ℝ) (q : Fin n → ℝ) (δ : ℝ)
    (hu : ∀ i ∈ M.A, |u i| ≤ δ)
    (hv : ∀ i ∈ M.A, |v i - b| ≤ δ) :
    (𝔼 ω : Sample I n,
      (M.paid s u v (fun i => row ω.1 i q) (fun j => row ω.2 j q) / √M.r
        - b * M.charge ω q s)^2) ≤ 21 * δ^2 * (q ⬝ᵥ q)^2 := by
  have e (ω : Sample I n) :
      M.paid s u v (fun i => row ω.1 i q) (fun j => row ω.2 j q) / √M.r
        - b * M.charge ω q s =
      (zz M.A (Equiv.refl _) u q ω.1 - zz M.A (M.p s) u q ω.2 +
        mix M.A (M.p s) (fun i => v i - b) q ω) / √M.r := by
    simp only [paid,charge,zz,mix,Equiv.refl_apply]
    rw [← mul_div_assoc, ← sub_div, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.expect_div]
  apply (div_le_iff₀ (by exact_mod_cast h.card_pos : 0 < (M.A.card : ℝ))).mpr
  have aux (x y z : ℝ) : (x-y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (x+y),sq_nonneg (y+z),sq_nonneg (x-z)]
  refine (Finset.expect_le_expect fun _ _ => aux ..).trans ?_
  rw [← Finset.mul_expect, Finset.expect_add_distrib,Finset.expect_add_distrib]
  rw [expect_sample, expect_sample (f := fun ω => (zz _ (M.p s) u q ω.2)^2)]
  simp only [Fintype.expect_const]
  linarith [zz_sq M.A (Equiv.refl _) u q δ hu,
    zz_sq M.A (M.p s) u q δ hu, mix_sq M.A (M.p s) (fun i => v i - b) q δ hv]

end Match

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
