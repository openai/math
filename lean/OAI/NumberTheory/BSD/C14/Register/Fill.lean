module

public import OAI.NumberTheory.BSD.C14.Register.Gap
import OAI.NumberTheory.BSD.C14.Register.Construct
import OAI.NumberTheory.BSD.C14.Register.Coherence

/-! Register bank existence, unconditional. -/

namespace OAI.NumberTheory.BSD.C14.Frames

public theorem exists_frames {A : AC} [A.Tensor] [A.Tilted] (w : Word A) :
    Nonempty (Frames w) :=
  w.nonempty_frames

public theorem gap_filled : Gap where
  frames := exists_frames

end OAI.NumberTheory.BSD.C14.Frames
