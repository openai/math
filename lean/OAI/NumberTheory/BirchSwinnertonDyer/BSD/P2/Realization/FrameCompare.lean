module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameNull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoxWide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameAccess

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Agreement of the integral frame with the rectangle frame
-/

namespace BSD.P2.Realization

variable (R : Realization) [R.World]

theorem exists_frameWide :
    Nonempty ((R.frame.restrict (wideNull_le_wide R.ref_nn)).Eqv
      (R.frameNull.restrict (wideNull_le_null R.ref_nn))) := by
  rw [frame_choice]
  exact R.exists_frame.choose_spec.1

/-- Restriction to wide null. -/
def frameWide :
    (R.frame.restrict (wideNull_le_wide R.ref_nn)).Eqv
      (R.frameNull.restrict (wideNull_le_null R.ref_nn)) :=
  Classical.choice R.exists_frameWide

/-- Restriction to wide rectangles. -/
def frameBox :
    (R.frame.restrict (wideRect_le_wide R.ref_nn)).Eqv
      (R.frameRect.restrict (wideRect_le_rect R.ref_nn)) :=
  (R.frameWide.restrict (wideRect_le_wideNull R.ref_nn)).trans
    (R.nullRect.restrict (wideRect_le_rect R.ref_nn))

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
