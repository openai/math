module

public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericScene
public import OAI.NumberTheory.Langlands.BlochKato.Section.SquareSweep
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI

/-!
# Square sweep theorem interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet Mark

namespace Fam

open ArithmeticGeometry.Langlands

variable {D : DivSys} (F : Fam D) [Scene F]

/-- Tensor laws on the generic lattice. `tensor` applies to jointly regular
score inputs and preserves each individual slope estimate. The outputs
are again jointly regular by the same theorem. -/
structure SweepFacts : Prop where
  bare : BareProduct F.Generic
  tensor {x y : Score2 F.Generic} (h : Apart x y)
      (hx : ∀ i, (F.free.pot i).Regular x) (hy : ∀ i, (F.free.pot i).Regular y) (i) :
    F.free.pot i (x+y) = F.free.pot i x + F.free.pot i y ∧
      ∀ ⦃s t⦄, (F.free.pot i).SlopeLe x s → (F.free.pot i).SlopeLe y t →
        (F.free.pot i).SlopeLe (x+y) (Real.sqrt (s^2+t^2))

/-- Global tensor theorem, §S8. -/
class SweepAPI : Prop where
  sweep {D : DivSys} (F : Fam D) [Scene F] [F.Sound] (hs : F.Swept) (hl : F.Localized) :
    F.SweepFacts

export SweepAPI (sweep)

variable {F}

theorem SweepFacts.regular (h : F.SweepFacts) {x y : Score2 F.Generic} (ha : Apart x y)
    (hx : ∀ i, (F.free.pot i).Regular x) (hy : ∀ i, (F.free.pot i).Regular y) (i) :
    (F.free.pot i).Regular (x+y) := by
  obtain ⟨_,hs⟩ := hx i
  obtain ⟨_,ht⟩ := hy i
  exact ⟨_,(h.tensor ha hx hy i).2 hs ht⟩

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
