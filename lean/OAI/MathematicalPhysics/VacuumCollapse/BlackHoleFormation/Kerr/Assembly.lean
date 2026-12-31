module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon.SecantProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Verify
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon.Registry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.StabilizeRegistry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor.Finish
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Variation
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Estimates
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Extract.Proof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactRegistry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Proof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrGaugeRegistry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Registry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Evo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeFinish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeleyProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSym
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.GalerkinEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryFinish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cov
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble

/-!
# Exterior Kerr evolution
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

namespace Kerr
open SmoothBranching
open scoped SmoothBranching.Assemble

public theorem stability : FlowAPI := by
  assemble stability_aux (scopes := [BlackHoleFormation.Assembly.Main, SmoothBranching.Assembly.Main]) (axes := [Ultra.UIdx])

end Kerr

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.stability
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
