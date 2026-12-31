module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# The regular pump
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra

variable [Request] [Design]

/-- A metric obtained from the regular station, and screw parameters.
In lab coordinates (compact metric). -/
class Puffer [Scene] where
  g : Hy (V 4 → Mat 4 4)
  d0 : Hy ℝ
  ω : Hy (V 3)

/-- How the pump diagonalizes. -/
@[instance_reducible]
def Puffer.diag [Blocks] [Diag] [∀ [Track], Puffer] : Puffer where
  g := takeDiag Puffer.g
  d0 := takeDiag Puffer.d0
  ω := takeDiag Puffer.ω

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Puffer.diag

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
