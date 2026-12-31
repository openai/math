module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Taylor

/-!
# Quantitative estimates: linearization and inverse stability

A few reusable bounds (for analyzing algorithms and perturbations).
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity
open scoped FastNormed

section Inverse

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {A B : E →L[𝕜] F}

/-- Resolvent estimate between two invertible linear maps. -/
theorem dist_inverse_le (ha : A.IsInvertible) (hb : B.IsInvertible) :
    dist A.inverse B.inverse ≤ ‖A.inverse‖ * dist A B * ‖B.inverse‖ := by
  have e : A.inverse - B.inverse = (A.inverse ∘L (B - A)) ∘L B.inverse := by
    refine ContinuousLinearMap.ext fun x => ?_
    change A.inverse x - B.inverse x = A.inverse (B (B.inverse x) - A (B.inverse x))
    rw [hb.self_apply_inverse, map_sub, ha.inverse_apply_self]
  rw [dist_eq_norm, e, dist_comm A B, dist_eq_norm]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_right (A.inverse.opNorm_comp_le _) (norm_nonneg _))

/-- Perturbations of invertible linear maps. -/
theorem isInvertible_of_dist [CompleteSpace E] (ha : A.IsInvertible)
    (h : ‖A.inverse‖ * dist A B < 1) : B.IsInvertible := by
  let D := A.inverse ∘L (A - B)
  rw [dist_eq_norm] at h
  have hd : ‖D‖ < 1 := (A.inverse.opNorm_comp_le _).trans_lt h
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hd
  have hj : (1 - D).IsInvertible := ⟨.ofUnit u, hu⟩
  have e : B = A ∘L (1 - D) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change _ = A (x - A.inverse (A x - B x))
    rw [map_sub, ha.self_apply_inverse, sub_sub_cancel]
  rw [e]
  exact ha.comp hj

private theorem arith {a b d K p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hK : a ≤ K) (h : K * d ≤ 1 / 2)
    (hr : p ≤ a * d * b) (ht : b - a ≤ p) :
    b ≤ 2 * K ∧ p ≤ (2 * K^2) * d := by
  have hm := mul_le_mul_of_nonneg_right hK hd
  have s := hr.trans (mul_le_mul_of_nonneg_right (hm.trans h) hb)
  have t : b ≤ 2 * K := by linear_combination 2*hK + 2*ht + 2*s
  exact ⟨t, hr.trans ((mul_le_mul hm t hb (mul_nonneg (ha.trans hK) hd)).trans_eq (by ring))⟩

/-- Inverse stability estimates. -/
theorem inverse_bound [CompleteSpace E] {K : ℝ} (ha : A.IsInvertible)
    (hK : ‖A.inverse‖ ≤ K) (h : K * dist A B ≤ 1 / 2) :
    B.IsInvertible ∧ ‖B.inverse‖ ≤ 2 * K ∧
    dist A.inverse B.inverse ≤ (2 * K^2) * dist A B := by
  have hb := isInvertible_of_dist ha <|
    (mul_le_mul_of_nonneg_right hK dist_nonneg).trans_lt (h.trans_lt one_half_lt_one)
  exact ⟨hb, arith (norm_nonneg _) (norm_nonneg _) dist_nonneg hK h (dist_inverse_le ha hb)
    (by rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le ..)⟩

end Inverse

section Linearization

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x v : E} {r M : ℝ}

/-- Quadratic remainder under uniform second derivative bound. -/
theorem norm_sub_linear_le
    (h : ∀ y ∈ ball x r, ContDiffAt ℝ 2 f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ M)
    (hv : ‖v‖ < r) :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M * ‖v‖^2 := by
  have hr := mem_ball_self (x := x) ((norm_nonneg _).trans_lt hv)
  have hz : x+v ∈ ball x r := (dist_self_add_left ..).trans_lt hv
  have hh := (convex_ball x r).segment_subset hr hz
  have ht := norm_sub_taylor_le (k := 1)
    (fun y hy => (h y (hh hy)).1) (fun y hy => (h y (hh hy)).2)
  rw [taylor_succ 0, taylor_zero, hom_one, sub_add_eq_sub_sub] at ht
  exact ht

/-- Finite difference quotient accuracy under a quadratic remainder bound. -/
theorem dist_slope_le {t : ℝ} {A : E →L[ℝ] F}
    (h : ‖f (x + t • v) - f x - A (t • v)‖ ≤ M * ‖t • v‖^2) (ht : 0 < t) :
    dist (A v) (t⁻¹ • (f (x + t • v) - f x)) ≤ M * ‖v‖^2 * t := by
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ht.ne')
  rw [dist_comm, dist_eq_norm, ← norm_smul,
    smul_sub, smul_inv_smul₀ ht.ne', ← map_smul]
  exact h.trans_eq (by rw [norm_smul, Real.norm_of_nonneg ht.le]; ring)

end Linearization
end OAI.MathematicalPhysics.NewtonianGravity
