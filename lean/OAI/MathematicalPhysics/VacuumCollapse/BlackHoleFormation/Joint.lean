module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.FinalStatement

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FlatRegistry

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Result
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalCanonicalProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EmissionProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Crossing

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.FinalTheorem
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.LocalModel.Registry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Fill
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.MiddleAssembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.MissionProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.PreserveGenerators
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Preserve.Resolve
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Reversal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.Temp.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Stable.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Scale
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Trap

/-!
# Visible collapse and hidden smooth continuations; comparison (VI §21)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
set_option maxHeartbeats 40000000

open scoped SmoothBranching.Assemble

public theorem results : Results := by
  assemble results_of (scopes := [SmoothBranching.Assembly.Main, BlackHoleFormation.Assembly.Main, BlackHoleFormation.Assembly.Joint])

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
