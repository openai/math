module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel.RelNorm

/-! # Estimates modulo an error -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel

set_option autoImplicit false

public section

open SmoothBranching.Ultra

variable {b : Bool} {s : Hy ℝ}

theorem mul_unit {r t : Hy ℝ} (hr : r ≲ 1) (ht : t ≲{b} s) : r*t ≲{b} s := by
  simpa only [one_mul] using Rel.mul_right hr ht

theorem mul_unit' {r t : Hy ℝ} (hr : r ≲{b} s) (ht : t ≲ 1) : r*t ≲{b} s := by
  simpa only [mul_one] using Rel.mul_left hr ht

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {x y z : Hy E}

theorem gap_self : ‖x-x‖ ≲{b} s := by
  simp only [sub_self]
  exact Rel.norm_zero

theorem gap_symm (h : ‖x-y‖ ≲{b} s) : ‖y-x‖ ≲{b} s := by
  simpa only [neg_sub] using Rel.norm_neg h

theorem gap_trans (h : ‖x-y‖ ≲{b} s) (g : ‖y-z‖ ≲{b} s) : ‖x-z‖ ≲{b} s := by
  simpa only [sub_add_sub_cancel] using Rel.norm_add h g

theorem of_gap (h : ‖x-y‖ ≲{b} s) (g : ‖y‖ ≲{b} s) : ‖x‖ ≲{b} s := by
  simpa only [sub_add_cancel] using Rel.norm_add h g

theorem gap_sum {ι : Type*} {f g : Hy (ι → E)} {I : Finset ι}
    (h : ∀ i ∈ I, ‖f i - g i‖ ≲{b} s) :
    ‖(∑ i ∈ I, f i) - ∑ i ∈ I, g i‖ ≲{b} s := by
  simpa only [Finset.sum_sub_distrib] using Rel.norm_sum h

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem gap_map (L : E →L[ℝ] F) (h : ‖x-y‖ ≲{b} s) : ‖L x - L y‖ ≲{b} s := by
  simpa only [map_sub] using Rel.norm_map L h

theorem gap_eval {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲ 1) (h : ‖x-y‖ ≲{b} s) :
    ‖L x - L y‖ ≲{b} s := by
  simpa only [map_sub] using Rel.norm_eval (Rel.mul_unit hL h)

theorem gap_smul {r : Hy ℝ} (hr : ‖r‖ ≲ 1) (h : ‖x-y‖ ≲{b} s) :
    ‖r • x - r • y‖ ≲{b} s := by
  simpa only [smul_sub] using Rel.norm_smul (Rel.mul_unit hr h)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel
