module

public import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Operator with a spectator
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {B X Y Z : C}

abbrev Leg (B X Y : C) := Mor (X ⊗ₒ B) (Y ⊗ₒ B)

namespace Leg

def swap (Z X B : C) : IsoA (Z ⊗ₒ X ⊗ₒ B) (X ⊗ₒ Z ⊗ₒ B) :=
  (tAssoc _ _ _).symm.trans <|
    ((tBraid Z X).tensor (.refl B)).trans (tAssoc _ _ _)

theorem swap_nat {B' : C} (Z : C) (f : Mor X Y) (g : Mor B B') :
    Z ◁ₐ (f ⊗ₐ g) ≫ₐ (swap Z Y B').hom =
      (swap Z X B).hom ≫ₐ f ⊗ₐ (Z ◁ₐ g) := by
  change _ ≫ₐ (tAssoc _ _ _).inv ≫ₐ (tBraid _ _).hom ▷ₐ _ ≫ₐ (tAssoc _ _ _).hom =
    ((tAssoc _ _ _).inv ≫ₐ (tBraid _ _).hom ▷ₐ _ ≫ₐ (tAssoc _ _ _).hom) ≫ₐ _

  rw [← Mor.seq_assoc, tAssoc_inv_nat, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc,
    ← tAssoc_nat, ← Mor.seq_assoc (_ ⊗ₐ _), tMap_seq_tMap, tBraid_nat]
  rw [← Mor.seq_assoc (_ ⊗ₐ _), tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

variable {B' B'' U : C} (Z : C)

/-- Slide a spectator next to a leg. -/
def slide : Mor (X ⊗ₒ B) (Y ⊗ₒ B') →+ Mor (X ⊗ₒ Z ⊗ₒ B) (Y ⊗ₒ Z ⊗ₒ B') where
  toFun f := (swap _ _ _).inv ≫ₐ Z ◁ₐ f ≫ₐ (swap _ _ _).hom
  map_zero' := by simp
  map_add' _ _ := by rw [tMap_add, Mor.add_seq, Mor.seq_add]

theorem slide_eq (f : Mor (X ⊗ₒ B) (Y ⊗ₒ B')) :
    slide Z f = (swap _ _ _).inv ≫ₐ Z ◁ₐ f ≫ₐ (swap _ _ _).hom := rfl

theorem slide_seq (f : Mor (X ⊗ₒ B) (Y ⊗ₒ B')) (g : Mor (Y ⊗ₒ B') (U ⊗ₒ B'')) :
    slide Z (f ≫ₐ g) = slide Z f ≫ₐ slide Z g := by
  simp only [slide_eq, wl_seq, Mor.seq_assoc, IsoA.hom_inv_seq]

theorem slide_tensor (f : Mor X Y) (g : Mor B B') :
    slide Z (f ⊗ₐ g) = f ⊗ₐ (Z ◁ₐ g) := by
  rw [slide_eq, swap_nat, IsoA.inv_hom_seq]

theorem slide_pure (f : Mor X Y) :
    slide Z (f ▷ₐ B) = f ▷ₐ (Z ⊗ₒ B) := by rw [slide_tensor, tMap_aid]

end Leg

end OAI.ArithmeticGeometry.Langlands.Script.Generic
