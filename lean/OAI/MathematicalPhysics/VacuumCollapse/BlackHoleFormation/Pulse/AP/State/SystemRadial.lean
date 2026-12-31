module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations

/-! # Radial source -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

variable (s : State) (w l : ℝ)

def L (j : ℕ) : Row :=
  fun i => s.ψ j * y l i + s.ψ (j + 1) * rc (s.z w) i

/-- Depth derivative of the connection, from the radial curvature equations. -/
def radial : Conn :=
  .mk (w • s.L w l 2) (w ^ 2 • s.L w l 3) (-s.L w l 1)
    (w • s.L w l 3) (-s.L w l 2 - rc (s.L w l 2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State
