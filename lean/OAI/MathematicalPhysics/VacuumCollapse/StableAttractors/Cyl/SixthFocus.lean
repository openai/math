module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Radii near the reference center of the marked orbit chart

`rad_sub_focus` compares radius to the center value 1/4 via
distance to the center in the sup norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

public section

theorem len_focus : len focus = 0.25 := /-impl-/ by
  rw [← sq_eq_sq₀ (len_nonneg _) (by norm_num), focus, X.len_sq_cons]
  simp

theorem len_sub_focus (y : X 3) : |len y - 0.25| ≤ 1.8 * ‖y - focus‖ := /-impl-/ by
  rw [← len_focus]
  refine (abs_len_sub_len_le ..).trans ((len_le _).trans ?_)
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _)

theorem rad_sub_focus (x : X 4) : |rad x - 0.25| ≤ 1.8 * ‖X.tail x - focus‖ := /-impl-/
  len_sub_focus _

theorem focus_far {x : X 4} (h : 0.33 ≤ rad x) : 0.04 < ‖X.tail x - focus‖ := /-impl-/ by
  linarith [(abs_le.mp (rad_sub_focus x)).2]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
