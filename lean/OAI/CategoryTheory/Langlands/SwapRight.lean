module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Swapping the right two factors
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X X' Y Y' Z Z' : C}

section
variable [SemTensor C]

def tSwapRight (X Y Z : C) : IsoA ((X ⊗ₒ Y) ⊗ₒ Z) ((X ⊗ₒ Z) ⊗ₒ Y) :=
  ((tRight Z).iso (tBraid X Y)).trans
    ((tAssoc Y X Z).trans (tBraid Y (X ⊗ₒ Z)))

theorem tSwapRight_hom (X Y Z : C) :
    (tSwapRight X Y Z).hom =
      (tBraid X Y).hom ▷ₐ Z ≫ₐ (tAssoc Y X Z).hom ≫ₐ (tBraid Y (X ⊗ₒ Z)).hom :=
  rfl

theorem tSwapRight_assoc (X Y Z : C) :
    (tSwapRight X Y Z).hom ≫ₐ (tAssoc X Z Y).hom =
      (tAssoc X Y Z).hom ≫ₐ X ◁ₐ (tBraid Y Z).hom := by
  rw [tSwapRight_hom, Mor.seq_assoc, Mor.seq_assoc, tHexagon]
  rw [← Mor.seq_assoc, ← wr_seq, tSymmetry, tMap_aid, Mor.aid_seq]

theorem tSwapRight_invol (X Y Z : C) :
    (tSwapRight X Y Z).hom ≫ₐ (tSwapRight X Z Y).hom = aid _ := by
  apply (tAssoc X Y Z).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, tSwapRight_assoc, raₐ% tSwapRight_assoc, ← wl_seq,
      tSymmetry, tMap_aid, Mor.seq_aid, Mor.aid_seq]

theorem tSwapRight_nat (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    (f ⊗ₐ g) ⊗ₐ h ≫ₐ (tSwapRight X' Y' Z').hom =
      (tSwapRight X Y Z).hom ≫ₐ (f ⊗ₐ h) ⊗ₐ g := by
  apply (tAssoc X' Z' Y').hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, tSwapRight_assoc, tAssoc_nat,
      raₐ% tSwapRight_assoc, raₐ% tAssoc_nat]
  rw [tMap_seq_tMap, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq, tBraid_nat]

theorem tSwapRight_mul (X Y Z W : C) :
    (tSwapRight X Y Z).hom ▷ₐ W ≫ₐ (tSwapRight (X ⊗ₒ Z) Y W).hom ≫ₐ
        (tAssoc X Z W).hom ▷ₐ Y =
      (tAssoc (X ⊗ₒ Y) Z W).hom ≫ₐ (tSwapRight X Y (Z ⊗ₒ W)).hom := by
  simp only [tSwapRight_hom, wr_seq, Mor.seq_assoc]
  -- Move the last arrow through the braid and cancel inner braids.
  rw [← tBraid_nat]
  rw [← Mor.seq_assoc _ ((tBraid _ Y).hom ▷ₐ W), ← wr_seq, tSymmetry, tMap_aid,
      Mor.aid_seq]
  rw [raₐ% tPentagon, raₐ% tAssoc_nat₁]

end

theorem tSwapRight_unit [Tensor C] (X Y : C) :
    (tSwapRight X Y (tUnit C)).hom ≫ₐ (tRUnit X).hom ▷ₐ Y =
      (tRUnit (X ⊗ₒ Y)).hom := by
  rw [← tTriangle, raₐ% tSwapRight_assoc, ← wl_seq, tBraid_tLUnit, tAssoc_tRUnit]

end OAI.CategoryTheory.Langlands
