module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine.LaunchCalibration
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FlatRegistry

/-!
# Calibrate

Now putting together the calibration proof (see `Launch.Calibration`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 40000000

open scoped Assemble

-- In each case assemble the inputs for combine,
-- then after assuming program inputs, assemble the calibration conclusion.

theorem auxA [Target] [Cal.Fork] [Cal.ClosedCase] : CalibratedA := by
  refine (assembled% combineA (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.DefaultChoices])) ?_
  intro _ _ _
  solve_assembled (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.DefaultChoices])

public theorem calibrationBandA [Target] : DialBand PrescribedA := by
  let : Cal.Fork := ⟨false⟩
  let : Cal.ClosedCase := ⟨rfl⟩
  exact auxA

theorem auxC [Target] [Cal.Fork] [Cal.CreasedCase] : CalibratedC := by
  refine (assembled% combineC (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.C])) ?_
  intro _ _ _
  solve_assembled (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.C])

public theorem calibrationBandC [Target] : DialBand PrescribedC := by
  let : Cal.Fork := ⟨true⟩
  let : Cal.CreasedCase := ⟨rfl⟩
  exact auxC

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine
