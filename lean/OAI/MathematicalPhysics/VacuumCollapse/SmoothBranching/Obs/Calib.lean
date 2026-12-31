module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block.Station

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false
public section

/-- Rate reserve to get a positive decay exponent for first-light frequencies
even on the scar. -/
class Calib [SceneData] : Prop where
  lt : SceneData.χ < 1

/-- Spacing of expansion blocks sufficient for the bunching estimates. -/
class Bunched [BaseStation] [Stride] [SceneData] [ECore] : Prop where
  prepared : Block.Prepared SceneData.s Stride.T

open Filter in
theorem Bunched.stride [Block.StationAPI] [Target] [BaseStation] [ECore] [SceneData] [SceneOK] :
    ∀ᶠ n in atTop, ∀ [Stride], Stride.reps = n → Bunched := by
  apply (Block.StationAPI.stride SceneOK.valid.toLocal).mono
  rintro _ prep _ rfl
  exact ⟨prep⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
