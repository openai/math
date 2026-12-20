module

public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.C06.Split.Wire
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.C04.RLim.Basic

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable {C D : Stage} [C.Tensor] [D.Tensor]

/-- Sends cocycles over any rank ultrapower (Type 0 index,
countably incomplete) to split cocycles.

Used for volume-preserving exact monoidal functors and compact
metrizable groups. -/
structure UltraSplit (F : AddFun C D) [F.Monoidal]
    (K : Type*) [Group K] [MeasurableSpace K] : Prop where
  maps {I : Type} {u : Ultrafilter I} [BSD.UFree u]
      {A B : Stage}
      [A.Full] [A.Bounded] [A.Tensor] [A.TensorFlat] [A.TensorVol]
      [B.Full] [B.Bounded] [B.Tensor] [B.TensorFlat] [B.TensorVol]
      {P : Transport (fun _ : I => C) A} [P.Exact] [P.Monoidal]
      {Q : Transport (fun _ : I => D) B} [Q.Exact] [Q.Monoidal]
      {H : AddFun A B} [H.Exact] [H.Monoidal] [H.Vol]
      (hp : P.Ultra u) (hq : Q.Ultra u)
      (σ : Transport.Square (fun i => i) (fun _ => F) H P Q)
      (hσ : σ.IsMonoidal) :
      H.MapsSplit K

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
