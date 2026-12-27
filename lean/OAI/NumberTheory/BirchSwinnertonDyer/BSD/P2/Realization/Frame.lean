module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameBasics
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameChoice

/-!
# Integral scalar frame

See FrameCompare for the canonical agreement on wide-null twists,
and in particular rectangles.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization


/-- The integral scalar frame. -/
public noncomputable def frame (R : Realization) [R.World] : R.FrameType := by
  exact R.exists_frame.choose

variable (R : Realization) [R.World]

public theorem frame_goodFrame : R.frame.GoodFrame := by
  exact R.exists_frame.choose_spec.2

public instance : R.frame.GoodFrame := R.frame_goodFrame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
