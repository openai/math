module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.Display
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.Report
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.Transplant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.LocalModel.Model
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine.Calibrate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FlatRegistry

/-!
# Providers for Hidden

## Closed-face collapse as a source of seed patches

Here we assemble in `SmoothBranching`, analogously to
`programmableVisibility`. The proof reuses the stages of that proof
with a new conclusion; see `Model`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.LocalModel

set_option autoImplicit false

set_option Elab.async false
set_option maxHeartbeats 40000000

section
open SmoothBranching
open scoped SmoothBranching.Assemble

local macro "flat% " f:ident : term =>
  `(assembled% $f
      (axes := [Ultra.UIdx])
      (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.DefaultChoices]))

public theorem seedAPI : SeedAPI := by
  let target : Target := ⟨100, le_rfl⟩
  obtain ⟨f, hf, calibrate⟩ := Engine.calibrationBandA.exists_of
  obtain ⟨s, hs, ha, hb⟩ := hf.exists_script
  refine calibrate s hs ha hb _ ?_
  clear calibrate hf hs ha hb
  unfold Engine.CalA
  intros
  subst f
  subst s
  refine (flat% Engine.chooseA) ?_
  intros
  refine (flat% success) ?_
  intro d _ _ _ _ _ _
  let run : Run := Target.run d
  exact flat% launched

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Hidden.LocalModel.seedAPI

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.LocalModel
