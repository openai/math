module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSPose

/-! The gauge used in pose preserves expandability. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

@[expose] public section

open ZoomCalc

class PoseEarTheory [PoseOp] : Prop where
  ear : ∀ [Zoom] {p : Pilot} {w : ℝ}, Okay p w →
    ∀ {h}, Decays w h → Ear w w 1 1 (pose p w h)
  L_ear : ∀ [Zoom] {p : Pilot} {w : ℝ}, Okay p w →
    ∀ {h}, Decays w h → Ear w w 1 (-1) (L p (pose p w h))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
