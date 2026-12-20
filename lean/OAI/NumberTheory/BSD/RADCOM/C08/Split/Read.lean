module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Exact
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Fitting producing finite tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet C08.Approx OAI.NumberTheory.HeckeWeil.AR

class ReadTask : Prop where
  read (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] (char : ℚ →+* (1 : C.Ob).End)
    (exactComm : ExactComm C)
    (K : Type) [MetricSpace K] [CompactSpace K] [Group K]
    [MeasurableSpace K] [BorelSpace K] (bi : Bi K)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I],
    ∃ α : ℝ, 0 < α ∧
    ∀ (X : C.Ob) (P : Label (X * X).End I) (k : I → K),
    0 < X.rk → Flat δ α X (fun i => P.event {i}) k →
    ∃ (S H : C.Ob) (T : Label (X * S * (X * S) * H).End K),
      S.rk = 1 ∧ H.rk = 1 ∧ Test T ∧
      ∀ O, MeasurableSet O →
        gap (T.cut O)
          ((Slot.ampTest X S H).cut (P.cut {i | ∃ y ∈ O, dist (k i) y ≤ ε})) ≤
            ε * (X * S * (X * S) * H).rk

end OAI.NumberTheory.BSD.RADCOM.Split
