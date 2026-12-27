module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameChoice
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Frame

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization

lemma frame_choice (R : Realization) [R.World] :
    R.frame = R.exists_frame.choose := by
  rfl

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
