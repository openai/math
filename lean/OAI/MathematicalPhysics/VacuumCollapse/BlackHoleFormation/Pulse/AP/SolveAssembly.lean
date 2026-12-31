module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveCauchyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveProlong
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveRealize
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Shell.SolveCauchy

/-! # AP evolution proofs -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
namespace Pulse.AP

public section
open SmoothBranching

theorem solveProvider [PDE.VarSymAPI] : SolveAPI :=
  Shell.goursat (Shell.solvable Torus.robust)

theorem cauchyProvider [PDE.VarSymAPI] : CauchyAPI :=
  Shell.cauchy (Shell.solvable Torus.robust)

end
end Pulse.AP

public section
namespace Assembly.Main
open Pulse.AP
attribute [scoped instance] solveProvider cauchyProvider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
