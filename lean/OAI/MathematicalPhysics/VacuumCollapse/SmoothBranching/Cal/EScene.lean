module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalELog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Fork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Calib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Stride

/-!
# Calibration extraction: station scene

On the closed horizon branch, align Scene (tangent station)
and Observable calibration records with the shared chamber choices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section

structure SceneStamp [Target] [BaseStation] [ECore] [SceneData] (S : ℕ) : Prop where
  scene : SceneOK
  calib : Obs.Calib
  good : Obs.EGain.GoodBase
  high : SceneData.s.Local (Target.r + 40100)
  slow : SceneData.χ < 0.001 / S

open Ultra

class EScene [Target] [ELog] [Fork] : Prop where
  ev : Fork.crease = false → Ev (fun [UIdx] =>
    ∃ d : SceneData, @SceneStamp _ ELog.base ELog.core d Param.S)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
