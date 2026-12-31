module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.FinalSeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine.Calibrate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FlatRegistry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Patch
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Integrate
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.MiddleLift
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap.Narrow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.PaintDensity
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.Run
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Horizon
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Preserve.Pilot
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Alignment.AlignmentProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.Temp.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Strip.StripProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Frames
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Registry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin.GateProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin.Run

/-!
# Proof of the visible seed

Assemble as for the creased SB case (`creasedPassage`); here we
configure the run with twin tracks and use the stronger visible outputs,
including the runway recutting prospects.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

-- Assembly

set_option Elab.async false
set_option maxHeartbeats 40000000

section
namespace Joint
open SmoothBranching
open scoped SmoothBranching.Assemble

local macro "pilot% " f:ident : term =>
  `(assembled% $f
      (axes := [Ultra.UIdx])
      (extras := [Twin.Selection.entry, Vertex.frames])
      (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.C, BlackHoleFormation.Assembly.Main, BlackHoleFormation.Assembly.Joint]))

public theorem seed [AF.API] [Preserve.API] : Seed := by
  let target : Target := ⟨100, le_rfl⟩
  obtain ⟨f, hf, calibrate⟩ := Engine.calibrationBandC.exists_of
  obtain ⟨s, hs, ha, hb⟩ := hf.exists_script
  refine calibrate s hs ha hb _ ?_
  unfold Engine.CalC
  intros
  refine (pilot% Engine.chooseC) ?_
  intros
  refine (pilot% liftPilot) ?_
  intro d _ _ _ _ _ _ _
  let run : Run := Target.run d
  exact pilot% tags

end Joint
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.seed
end Assembly.Joint

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
