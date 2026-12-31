module

public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Coherence formulas for interchange -/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open scoped Ac

variable {C : Ac}

section
variable [SemTensor C] {A B D E A' B' D' E' : C}

theorem tInterchange_symm (A B D E : C) :
    (tInterchange A B D E).symm = tInterchange A D B E :=
  IsoA.ext (by simp [tInterchange, tBraid_inv])

theorem tInterchange_inv (A B D E : C) :
    (tInterchange A B D E).inv = (tInterchange A D B E).hom :=
  congrArg IsoA.hom (tInterchange_symm ..)

theorem tInterchange_nat (f : Mor A A') (g : Mor B B') (h : Mor D D') (k : Mor E E') :
    (f ⊗ₐ g) ⊗ₐ (h ⊗ₐ k) ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ (f ⊗ₐ h) ⊗ₐ (g ⊗ₐ k) := by
  simp only [tInterchange, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom,
    Mor.seq_assoc]
  rw [raₐ% tAssoc_nat, ← tAssoc_inv_nat]
  congr 1
  rw [← Mor.seq_assoc, ← Mor.seq_assoc (_ ⊗ₐ _), ← tMap_seq, ← tMap_seq,
    Mor.seq_aid, Mor.aid_seq]

  rw [raₐ% tAssoc_inv_nat, ← raₐ% tMap_seq, tBraid_nat, Mor.seq_aid]
  simp only [Mor.seq_assoc, ← tAssoc_nat, ← raₐ% tMap_seq, Mor.aid_seq]

theorem tInterchange_inv_nat (f : Mor A A') (g : Mor B B') (h : Mor D D') (k : Mor E E') :
    (f ⊗ₐ h) ⊗ₐ (g ⊗ₐ k) ≫ₐ (tInterchange ..).inv =
      (tInterchange ..).inv ≫ₐ (f ⊗ₐ g) ⊗ₐ (h ⊗ₐ k) :=
  IsoA.inv_natural (tInterchange_nat f g h k)

end

variable [Tensor C]

theorem tInterchange_assoc (A B D E F G : C) :
    (tInterchange A B D E).hom ▷ₐ (F ⊗ₒ G) ≫ₐ
      (tInterchange ..).hom ≫ₐ (tAssoc ..).hom ⊗ₐ (tAssoc ..).hom =
    (tAssoc ..).hom ≫ₐ
      _ ◁ₐ (tInterchange ..).hom ≫ₐ (tInterchange ..).hom := by
  unfold tInterchange
  strings

theorem tInterchange_braid (A B D E : C) :
    (tInterchange A B D E).hom ≫ₐ (tBraid ..).hom ⊗ₐ (tBraid ..).hom =
    (tBraid ..).hom ≫ₐ (tInterchange ..).hom := by
  unfold tInterchange
  strings

theorem tInterchange_lUnit (A B : C) :
    (tInterchange (tUnit C) (tUnit C) A B).hom ≫ₐ (tLUnit _).hom ⊗ₐ (tLUnit _).hom =
    (tLUnit _).hom ▷ₐ _ ≫ₐ (tLUnit _).hom := by
  unfold tInterchange
  strings

theorem tInterchange_rUnit (A B : C) :
    (tInterchange A B (tUnit C) (tUnit C)).hom ≫ₐ (tRUnit _).hom ⊗ₐ (tRUnit _).hom =
    _ ◁ₐ (tLUnit _).hom ≫ₐ (tRUnit _).hom := by
  unfold tInterchange
  strings

end OAI.CategoryTheory.Langlands
