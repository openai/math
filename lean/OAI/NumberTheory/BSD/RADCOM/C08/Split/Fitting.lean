module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.LabelDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Fitting label
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Decode finite integer eigenvalues with an equivariant label. -/
class FittingTask : Prop where
  decode {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] (char : ℚ →+* (1 : C.Ob).End)
    {X : C.Ob} (d : X.End)
    {I : Type} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (n : I ↪ ℕ) :
    ∃ P : Label X.End I,
      (∀ i, (d - ↑(n i)).arr.ker ≤ P.cut {i}) ∧
      ∀ {Y : C.Ob} (s : Slot X Y) (g : Y.End), Commute (s.op d) g →
        ∀ A, Commute (s.op (P.event A)) g

end OAI.NumberTheory.BSD.RADCOM.Split
