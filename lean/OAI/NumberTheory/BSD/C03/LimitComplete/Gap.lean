module

public import OAI.NumberTheory.BSD.C03.LimitComplete.Defs
public import OAI.NumberTheory.BSD.C03.Transport.Defs

public section

namespace OAI.NumberTheory.BSD.AC

class LimitCompleteAPI : Prop where
  get {ι : Type} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
      [∀ i, (A i).Tensor] [B.Tensor]
      (P : Transport u A B) [P.IsLimit] :
    B.TorsionComplete ∧ B.ChainComplete
  get_one {ι : Type 1} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
      [∀ i, (A i).Tensor] [B.Tensor]
      (P : Transport u A B) [P.IsLimit] :
    B.TorsionComplete ∧ B.ChainComplete

end OAI.NumberTheory.BSD.AC
