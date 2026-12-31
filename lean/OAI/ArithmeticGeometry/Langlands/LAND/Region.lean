module

public import OAI.NumberTheory.Langlands.RankedUltralimitTensor

/-! # Closure of ambient regions

A region is simply a predicate on Q-linear measured abelian tensor categories.
`Region.Closed` is closure under ranked ultralimits.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands

abbrev Region :=
  (C : Ac.{0}) → [Tensor C] → [Abel C] → [Measured C] → [TensorMeasured C] → [QLinear C] → Prop

def Region.Closed [Serre.Available.{0}] (s : Region) : Prop :=
  ∀ ⦃I : Type⦄ (U : UFrame I) (C : I → Ac.{0})
    [∀ i, Tensor (C i)] [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    [∀ i, TensorMeasured (C i)] [∀ i, QLinear (C i)],
    (∀ i, s (C i)) → s (U.ranked C).cat

end OAI.ArithmeticGeometry.Langlands.LAND
