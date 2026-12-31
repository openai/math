module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future.API

-- Providers
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Registry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot.Band.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Joint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Adapter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Hulls
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics.Reference
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal.Control
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalRoughProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyFarProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeImpl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Param
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.SolverImpl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical.BuildPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Normalize.SolveNormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Strip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.Grade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeleyProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PastWedgeFarProof
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future.Construction
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future.Solve
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future.Reference
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.FutureStrip

/-!
# II.B (exterior stability)

Here, just final assembly for Future.stability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity

set_option autoImplicit false
open scoped SmoothBranching.Assembly.Main Assembly
set_option synthInstance.maxSize 3000

/-- Paper II principal theorem B, exterior part. -/
public theorem exterior_stability {L : Reference} {d f} (h : L.Future 4000 d f) :
    Future.Stable L d f :=
  Future.stability h

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity
