module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite Schur test
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Finset

variable {I J : Type*} {C D : ℝ}

/-- Squared ℓ² bound by row times column budget (nonnegative row budget). -/
public theorem schur_sum (R : Finset I) (Q : Finset J) {g : J → I → ℝ} (hc : 0 ≤ C)
    (hg : ∀ j i, 0 ≤ g j i)
    (hrow : ∀ j ∈ Q, ∑ i ∈ R, g j i ≤ C)
    (hcol : ∀ i ∈ R, ∑ j ∈ Q, g j i ≤ D)
    (x : I → ℝ) :
    ∑ j ∈ Q, (∑ i ∈ R, g j i * x i)^2 ≤ C*D * ∑ i ∈ R, x i ^ 2 := calc
  _ ≤ ∑ j ∈ Q, C * ∑ i ∈ R, g j i * x i ^ 2 := by
    refine sum_le_sum fun j hj => ?_
    have hn (i) (_ : i ∈ R) : 0 ≤ g j i * x i ^ 2 := mul_nonneg (hg ..) (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow _ hj) (sum_nonneg hn))
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul R (fun _ _ => hg ..) hn
      (fun _ _ => by rw [mul_pow, ← mul_assoc, ← sq])
  _ ≤ _ := by
    rw [← mul_sum, mul_assoc, sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hcol _ hi) (sq_nonneg _)

/-- Quadratic form bound in the symmetric case. -/
public theorem schur_symm (R : Finset I) {g : I → I → ℝ} (hc : 0 ≤ C)
    (hg : ∀ i j, 0 ≤ g i j) (hs : ∀ i j, g i j = g j i)
    (hr : ∀ i ∈ R, ∑ j ∈ R, g i j ≤ C) (x : I → ℝ) :
    ∑ i ∈ R, ∑ j ∈ R, g i j * (x i * x j) ≤ C * ∑ i ∈ R, x i ^ 2 := by
  have hcol (j) (hj : j ∈ R) : ∑ i ∈ R, g i j ≤ C := by simp_rw [← hs j]; exact hr _ hj
  have h := sum_nonneg (fun i (_ : i ∈ R) => sq_nonneg (x i))
  simp_rw [mul_left_comm (g _ _) (x _), ← mul_sum]
  refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq ..).trans ?_) (mul_nonneg hc h)
  refine (mul_le_mul_of_nonneg_left (schur_sum R R hc hg hr hcol x) h).trans_eq ?_
  simp only [sq]
  ac_rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
