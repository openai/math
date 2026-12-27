module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Flex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Grow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Coat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WindowSteps

/-!
# Slice frames

Each ordinary slice satisfies the frame rules, with the margins
coming from canonical coating. See `frame` below and `FrameG`
for the same after Glass change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat

variable {C : Context} (W : WX C)
variable {w : W.α → Wrd W.I}

/-- Both margins for leg slices. -/
abbrev margins (hw : W.Valid w) := Leg.sliceMargin hw.ctrl C.model.cost (b := W.b)

theorem frame (hw : W.Valid w) :
    LegTwist.SliceFrame (RΓ (W.X w)) (W.margins hw) (W.margins hw) FrameRule := by
  exact W.rawFrame hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
