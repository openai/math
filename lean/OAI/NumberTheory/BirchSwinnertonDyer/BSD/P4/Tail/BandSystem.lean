module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fixed

/-!
# Tests for a Laurent band system

Here depths are additive; delay hypotheses use log depths in the
positive tail.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail

open CategoryTheory Limits Filter
open BSD.P4.Wide BSD.P3.Stars BSD.SharedCat

universe v u

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
  {C : Type u} [Category.{v} C] [Abelian C]

/-- Restrictions over each fixed root preserve depth. -/
def RootStrict (X : Subtype p ⥤ Band C) : Prop :=
  ∀ ⦃A B⦄ (f : A ⟶ B), A.val.root = B.val.root → (X.map f).Fits 1

/-- Delays in log depth. -/
def BandSpeed (X : Subtype p ⥤ Band C) : Prop :=
  ∀ ⦃A B⦄ (f : A ⟶ B) (d e : ℝ), B.val.mask.Nonempty →
    Aster.Delay d A.val B.val → e < d →
    ∀ᶠ h in atTop, (X.map f).Allows (Real.exp h) (Real.exp (h + e))

namespace RootStrict

variable {X : Subtype p ⥤ Band C} (s : RootStrict X)

lemma root (s : RootStrict X) (r : ι) : StrictDiagram (atRoot X r) :=
  fun A B f => s (A:=⟨_,A.property.1⟩) (B:=⟨_,B.property.1⟩)
    (homOfLE (leOfHom f)) (A.property.2.trans B.property.2.symm)

variable [LinearOrder ι]

/-- Tests on bands: shrinking and guarded subdivision. The guard `g`
may depend on the cut but is uniform in the band. -/
structure Basic : Prop where
  empty (A) : A.val.mask = ∅ → ∀ k l, IsZero ((X.obj A).B k l)
  epic (r k l) : EpicShrink ((s.root r).band k l)
  shrink (r k l) : AcyclicShrink ((s.root r).band k l)
  guard (r c h) :
    ∃ (g : ℝ) (hg : 0 ≤ g), ∀ k l, Guard
      (cutMap c h ((s.root r).tr (sub_le_self k hg) (sub_le_self l hg)))

def Insert (ℓ : ℝ) (bw : ι → ℝ) : Prop :=
  ∀ r k l, AcyclicInsert ((s.root r).band k l) ℓ bw

end RootStrict
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail
