module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Twist

/-!
# Interpreting slot statistics in an abelian category
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits BSD.SharedCat

namespace BSD.P2.LocalLen

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The cohomology of slots on `R` lies in the subcategory. -/
def WorksOn (L : LocalLen C) (R : ChDiagram T C) : Prop :=
  ∀ ps D k, L.ok ((((slot ps).obj R).obj D).homology k)

/-- Slot statistics: Betti numbers are lengths. -/
def slotStat (L : LocalLen C) (R : ChDiagram T C) : SlotStat T where
  betti ps D k := L.len ((((slot ps).obj R).obj D).homology k)

variable {R : ChDiagram T C} {L : LocalLen C}
variable {ps : List (Cut T)} {D : T} {k : ℤ}

lemma betti (L : LocalLen C) (R : ChDiagram T C) (ps D k) :
    (L.slotStat R).betti ps D k = L.len ((((slot ps).obj R).obj D).homology k) := rfl

lemma Faithful.betti_zero (h : L.Faithful) (hw : L.WorksOn R)
    (hb : (L.slotStat R).betti ps D k = 0) :
    IsZero ((((slot ps).obj R).obj D).homology k) :=
  h (hw ..) hb

end BSD.P2.LocalLen

end OAI.NumberTheory.BirchSwinnertonDyer
