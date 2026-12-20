module

public import OAI.NumberTheory.BSD.Central.Arith.Tests
public import OAI.NumberTheory.BSD.Central.Arith.Trim
public import OAI.NumberTheory.BSD.C03.Transport.Defs

/-! # Tests transfer (API) -/

public section

namespace OAI.NumberTheory.BSD
namespace AC.TestsWith

class Transfer : Prop where
  map {A B : AC} [A.Tensor] [A.Ntensor] [B.Tensor] [B.Ntensor]
    (F : A.Strong B) {s} (h : A.TestsWith s) : B.TestsWith s
  pull {A B : AC} [A.Tensor] [A.Ntensor] [B.Tensor] [B.Ntensor]
    (F : A.Strong B) [F.C.Full] [F.C.EssSurj] {s} (h : B.TestsWith s) : A.TestsWith s
  transport {ι : Type} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
    [∀ i, (A i).Tensor] [∀ i, (A i).Ntensor] [B.Tensor] [B.Ntensor]
    (P : AC.Transport u A B) {s} (h : ∀ i, (A i).TestsWith s) : B.TestsWith s

export Transfer (map pull transport)

theorem trim [Transfer] {A : AC} [A.Tensor] [A.Ntensor] {s} (h : A.TestsWith s) :
    A.trim.TestsWith s :=
  pull A.trimStrong h

end AC.TestsWith

namespace ArithSys.Tests

variable [AC.TestsWith.Transfer] {S T : ArithSys}

theorem map (e : S.Ext T) (h : S.Tests) : T.Tests :=
  let ⟨_, g⟩ := h; ⟨_, g.map e.F⟩

theorem pull (e : S.Ext T) [e.F.C.Full] [e.F.C.EssSurj] (h : T.Tests) : S.Tests :=
  let ⟨_, g⟩ := h; ⟨_, g.pull e.F⟩

theorem trim [Pull] (h : T.Tests) : T.trim.Tests :=
  h.pull T.trimExt

end ArithSys.Tests
end OAI.NumberTheory.BSD
