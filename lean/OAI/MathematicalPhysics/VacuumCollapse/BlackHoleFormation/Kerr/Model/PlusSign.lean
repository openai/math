module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusParams
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Sign of the lapse polynomial
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
public section

open SmoothBranching
open scoped SmoothBranching.RealArith

variable {p : V 4} (hp : ‖p‖ < 1/100) {r : ℝ}
include hp

/-- Factorization at the outer horizon. -/
lemma D_factor (r : ℝ) : D p r = (xPlus p - r) * (rPlus p - r * spinSq p) := by
  rw [D, A]
  rarith [xPlus_mul hp, (plus_spinSq hp) * r]

lemma factor_pos (hr : r < 2) : 0 < rPlus p - r * spinSq p := by
  rarith [(rPlus_bounds hp).1, spinSq_lt hp, hr * (spinSq_nonneg p)]

lemma D_pos_outer (hr : r < xPlus p) : 0 < D p r := by
  rw [D_factor hp]
  exact mul_pos (sub_pos.mpr hr)
    (factor_pos hp (hr.trans (band_lt (xPlus_mem hp))))

lemma D_neg_inner (hr : r < 2) (h : xPlus p < r) : D p r < 0 := by
  rw [D_factor hp]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr h) (factor_pos hp hr)

lemma P_nonneg_outer (hr : r ≤ xPlus p) : 0 ≤ P p r := by
  rcases hr.eq_or_lt with rfl|h
  · exact (P_plus hp).ge
  exact mul_nonneg (sq_nonneg _) (D_pos_outer hp h).le

lemma P_neg_inner (hr : r < 2) (h : xPlus p < r) : P p r < 0 :=
  mul_neg_of_pos_of_neg (sq_pos_of_pos ((xPlus_pos hp).trans h)) (D_neg_inner hp hr h)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
