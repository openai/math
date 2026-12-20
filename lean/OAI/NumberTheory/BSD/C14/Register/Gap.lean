module

public import OAI.NumberTheory.BSD.C14.Register.Frames
public import OAI.NumberTheory.BSD.C03.Slope.Conv

/-! Obligation: existence of the register bank. -/

namespace OAI.NumberTheory.BSD.C14.Frames

public class Gap : Prop where
  frames {A : AC} [A.Tensor] [A.Tilted] (w : Word A) : Nonempty (Frames w)

end OAI.NumberTheory.BSD.C14.Frames
