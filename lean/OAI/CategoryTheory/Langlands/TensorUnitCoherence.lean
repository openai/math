module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.GA.SGUnit

/-! One-leg associator moves and coherence with unit. -/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X X' Y Y' Z Z' : C}

section

variable [SemTensor C]

theorem tAssoc_nat₁ (f : Mor X X') (Y Z : C) :
    (f ▷ₐ Y) ▷ₐ Z ≫ₐ (tAssoc X' Y Z).hom =
      (tAssoc X Y Z).hom ≫ₐ f ▷ₐ (Y ⊗ₒ Z) := by
  rw [tAssoc_nat, tMap_aid]

theorem tAssoc_nat₂ (X : C) (g : Mor Y Y') (Z : C) :
    (X ◁ₐ g) ▷ₐ Z ≫ₐ (tAssoc X Y' Z).hom =
      (tAssoc X Y Z).hom ≫ₐ X ◁ₐ (g ▷ₐ Z) :=
  tAssoc_nat _ _ _

theorem tAssoc_nat₃ (X Y : C) (h : Mor Z Z') :
    (X ⊗ₒ Y) ◁ₐ h ≫ₐ (tAssoc X Y Z').hom =
      (tAssoc X Y Z).hom ≫ₐ X ◁ₐ Y ◁ₐ h := by
  rw [← tAssoc_nat, tMap_aid]

end

variable [Tensor C]

theorem tAssoc_tLUnit (X Y : C) :
    (tAssoc (tUnit C) X Y).hom ≫ₐ (tLUnit (X ⊗ₒ Y)).hom = (tLUnit X).hom ▷ₐ Y :=
  congrArg IsoA.hom (GA.assoc_lUnit (G := C.core) X Y)

theorem tAssoc_tRUnit (X Y : C) :
    (tAssoc X Y (tUnit C)).hom ≫ₐ X ◁ₐ (tRUnit Y).hom = (tRUnit (X ⊗ₒ Y)).hom :=
  congrArg IsoA.hom (GA.assoc_rUnit (G := C.core) X Y)

theorem tLUnit_tUnit : tLUnit (tUnit C) = tRUnit (tUnit C) :=
  GA.lUnit_one (G := C.core)

theorem tBraid_tLUnit (X : C) :
    (tBraid X (tUnit C)).hom ≫ₐ (tLUnit X).hom = (tRUnit X).hom :=
  congrArg IsoA.hom (GA.braid_lUnit (G := C.core) X)

theorem tBraid_tRUnit (X : C) :
    (tBraid (tUnit C) X).hom ≫ₐ (tRUnit X).hom = (tLUnit X).hom :=
  congrArg IsoA.hom (GA.braid_rUnit (G := C.core) X)

end OAI.CategoryTheory.Langlands
