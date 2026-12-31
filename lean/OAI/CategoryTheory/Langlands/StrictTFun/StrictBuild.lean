module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Constructing strict tensor functors

When constructing a TFun strictly preserving tensor product and unit,
use `mul _ _ := IsoA.refl _` and `unit := IsoA.refl _`. The remaining
goals for the five coherence fields reduce to unwhiskered goals
"map(operation) = operation" by applying the lemmas here.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands.StrictTFun

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac}

theorem mul_nat {X Y : C} {f m : Mor X Y} (h : m = f) :
    f ≫ₐ aid _ = aid _ ≫ₐ m := by simp [h]

theorem assoc [SemTensor C] {X Y Z : C} {f : Mor ((X ⊗ₒ Y) ⊗ₒ Z) (X ⊗ₒ Y ⊗ₒ Z)}
    (h : f = (tAssoc X Y Z).hom) :
    aid (X ⊗ₒ Y) ▷ₐ Z ≫ₐ aid _ ≫ₐ f =
    (tAssoc X Y Z).hom ≫ₐ X ◁ₐ aid (Y ⊗ₒ Z) ≫ₐ aid _ := by simp [h]

theorem braid {X Y : C} {m f : Mor X Y} (h : m = f) :
    aid _ ≫ₐ m = f ≫ₐ aid _ := by simp [h]

variable [Tensor C]

theorem lunit {X : C} {f : Mor (tUnit C ⊗ₒ X) X}
    (h : f = (tLUnit X).hom) :
    aid (tUnit C) ▷ₐ X ≫ₐ aid _ ≫ₐ f = (tLUnit X).hom := by simp [h]

theorem runit {X : C} {f : Mor (X ⊗ₒ tUnit C) X}
    (h : f = (tRUnit X).hom) :
    X ◁ₐ aid (tUnit C) ≫ₐ aid _ ≫ₐ f = (tRUnit X).hom := by simp [h]

end OAI.CategoryTheory.Langlands.StrictTFun
