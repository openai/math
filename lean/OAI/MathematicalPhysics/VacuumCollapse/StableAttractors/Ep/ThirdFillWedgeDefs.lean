module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgePlay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned

/-!
# The actual wedge
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

variable [Epoch] [Cur]

theorem wedge_def (a : ℝ) :
    wedge a = chart '' (play chart a).wedge := /-impl-/ by rfl

theorem Wpunct_def (a : ℝ) :
    Wpunct a = chart '' ((play chart a).wedge ∩ (play chart a).punct) := /-impl-/ by rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
