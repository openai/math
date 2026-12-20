module

public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
public import OAI.NumberTheory.BSD.C14.Signed.Gauge
public import OAI.NumberTheory.BSD.C14.Signed.Binary
public import OAI.NumberTheory.BSD.C14.Register.Frames

/-! # Availability of a gauge -/

namespace OAI.NumberTheory.BSD.C14.Gauge

public class Theorem : Prop where
  available {A : AC} [A.Tensor] [A.Ntensor] :
    Nonempty (Binary A.N) → ∃ w : Word A, ∀ F : Frames w, Nonempty (Gauge F.B)

end OAI.NumberTheory.BSD.C14.Gauge
