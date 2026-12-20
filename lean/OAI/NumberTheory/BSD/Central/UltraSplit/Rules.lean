module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import OAI.NumberTheory.BSD.Central.UltraSplit.Core
public import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Ultra.Square.NatIso

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage

class OAI.NumberTheory.BSD.UltraSplitRules : Prop where
  compose {C D E : Stage}
      [C.Full] [C.Bounded] [C.Tensor] [C.TensorFlat] [C.TensorVol]
      [D.Full] [D.Bounded] [D.Tensor] [D.TensorFlat] [D.TensorVol]
      [E.Full] [E.Bounded] [E.Tensor] [E.TensorFlat] [E.TensorVol]
      (F : AddFun C D) [F.Exact] [F.Monoidal] [F.Vol]
      (G : AddFun D E) [G.Exact] [G.Monoidal] [G.Vol]
      (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [CompactSpace K] [TopologicalSpace.MetrizableSpace K] [MeasurableSpace K] [BorelSpace K] :
      F.UltraSplit K ∨ G.UltraSplit K → (G.comp F).UltraSplit K

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.UltraSplit

variable {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]

theorem congr {K : Type*} [Group K] [MeasurableSpace K]
    {F G : AddFun C D} [F.Monoidal] [G.Monoidal]
    (h : F.UltraSplit K) {e : F.NatIso G} (he : e.IsMonoidal) :
    G.UltraSplit K where
  maps hp hq σ hσ :=
    h.maps hp hq (σ.changeLeft (fun _ => e.symm)) (hσ.changeLeft fun _ => he.symm)

variable [C.Full] [C.Bounded] [C.TensorFlat] [C.TensorVol]
  [D.Full] [D.Bounded] [D.TensorFlat] [D.TensorVol]
  [E.Full] [E.Bounded] [E.TensorFlat] [E.TensorVol]
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [TopologicalSpace.MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
  [BSD.UltraSplitRules]

theorem pre {G : AddFun D E} [G.Exact] [G.Monoidal] [G.Vol]
    (h : G.UltraSplit K) (F : AddFun C D) [F.Exact] [F.Monoidal] [F.Vol] :
    (G.comp F).UltraSplit K :=
  BSD.UltraSplitRules.compose F G K (.inr h)

theorem post {F : AddFun C D} [F.Exact] [F.Monoidal] [F.Vol]
    (h : F.UltraSplit K) (G : AddFun D E) [G.Exact] [G.Monoidal] [G.Vol] :
    (G.comp F).UltraSplit K :=
  BSD.UltraSplitRules.compose F G K (.inl h)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.UltraSplit
