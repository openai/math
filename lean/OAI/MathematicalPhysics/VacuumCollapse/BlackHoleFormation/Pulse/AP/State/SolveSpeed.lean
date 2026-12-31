module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemState

/-! # Outflow speed -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Graphs w=f(v) with derivative below this speed are spacelike
(strictly positive evolution matrix in this normal, on good states). -/
def speed (s : State) (w l : ℝ) : ℝ :=
  l * ((s.Y w l 3).re - Complex.normSq (s.Z w 3))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State
