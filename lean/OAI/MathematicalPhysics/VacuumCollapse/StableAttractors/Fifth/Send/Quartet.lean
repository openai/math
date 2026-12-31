module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendStyle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Planar

/-!
# Geometry of the common final quartet

COM with irrational pairing between the two directions, in one spatial
plane. Thus generic; common transverse label addresses. And the chosen
screen at zero tilt is positive on the input rays, zero on the output; a
tiny tilt gives positivity also there.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send

set_option autoImplicit false

theorem quartet_z (i : Fin 3) : (quartet.leaf i).dir 2 ≤ 0.75 :=
  Far.Planar.height true i

theorem quartet_ok : quartet.Ok := Far.Planar.ok true

theorem quartet_generic : quartet.Generic := Far.Planar.generic true

private theorem tilt_dot (d u v : ℝ) :
    tilt d ⬝ᵥ (finLabel u v).ray = 1 + d - v := by
  rw [dotProduct, Fin.sum_univ_four]
  simp [tilt, Label.ray, finLabel, X.cons, sub_eq_add_neg]

theorem tilt_dot_out (d : ℝ) : tilt d ⬝ᵥ quartet.out.ray = d := by
  change tilt d ⬝ᵥ (finLabel 0 1).ray = d
  rw [tilt_dot, add_sub_cancel_left]

theorem tilt_dot_leaf (i : Fin 3) (d : ℝ) :
    d + 0.25 ≤ tilt d ⬝ᵥ (quartet.leaf i).ray := by
  suffices tilt d ⬝ᵥ (quartet.leaf i).ray = 1 + d - (quartet.leaf i).dir 2 by
    rw [this]
    linarith only [quartet_z i]
  fin_cases i <;> exact tilt_dot _ _ _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send
