module

public import OAI.NumberTheory.BSD.Central.Arith.TestTransfer
public import OAI.NumberTheory.BSD.C14.Signed.Persistence
import OAI.NumberTheory.BSD.C05.Sep.Transfer
import OAI.NumberTheory.BSD.Cat.AddEquivalence
import OAI.NumberTheory.BSD.Cat.Neutral.Strong
import OAI.NumberTheory.BSD.Cat.Neutral.Transport

/-! # Preservation of the two tests -/

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.AC.TestsWith

section

variable [Binary.Persistence] {s : Sep.Schedule}

variable {A B : AC} [A.Tensor] [A.Ntensor] [B.Tensor] [B.Ntensor]

private theorem push (F : AddFun A.N B.N) [F.Exact] [F.Monoidal] [F.Vol] (h : A.TestsWith s) :
    B.TestsWith s :=
  ⟨h.sep.map F F.vol_obj, Binary.Persistence.map F h.binary⟩

private theorem push_strong (F : A.Strong B) (h : A.TestsWith s) : B.TestsWith s := push F.N h

private theorem pull_strong (F : A.Strong B) [F.C.Full] [F.C.EssSurj] (h : B.TestsWith s) :
    A.TestsWith s :=
  push F.N.inverse h

end

public theorem transfer_of_binary [Binary.Persistence] : Transfer where
  map F _ h := push_strong F h
  pull F _ _ _ h := pull_strong F h
  transport {ι u A} _ _ _ _ _ P _ h := by
    have ha (X : ∀ i, (A i).N.Obj) (hX : ∀ i, (X i).vol = 1) : P.N.adm X :=
      P.admN ⟨1, Filter.Eventually.of_forall fun i => (hX i).le⟩
    exact ⟨Sep.Good.transport P.limitN ha (fun i => (h i).sep),
      Binary.Persistence.ultra P.limitN ha (fun i => (h i).binary)⟩

end OAI.NumberTheory.BSD.AC.TestsWith
