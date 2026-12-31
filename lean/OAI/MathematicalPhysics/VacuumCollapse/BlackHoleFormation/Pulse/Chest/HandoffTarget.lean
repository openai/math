module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffNear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Model

/-!
# Late reference state
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest

set_option autoImplicit false
noncomputable section
open SmoothBranching

/-- Target state for comparison to Kerr mass one, specific angular
momentum `a`. The equations need not hold beyond linear order. -/
def target (a : V 3) : Chest :=
  ⟨AP.KP.model 1 ((-3 : ℝ) • a), 0⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest
