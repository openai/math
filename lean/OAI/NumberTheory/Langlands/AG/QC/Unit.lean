module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Unit quasi-coherent module

The pointwise ring, unit for tensor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X Y : Space k}

theorem unit_isBC_aux {A B : CommAlgCat.{0} k} (φ : A ⟶ B) :
    IsBC (φ.hom : A →+* B).toSemilinearMap :=
  IsBC.ringHom _

/-- The unit quasi-coherent module. -/
abbrev unit (X : Space k) : QC X where
  obj {A} _ := ModuleCat.of A A
  map φ _ := φ
  map_add' φ _ := φ.hom.map_add
  map_smul' φ _ := φ.hom.map_mul
  map_id _ _ := rfl
  map_map _ _ _ _ _ := rfl
  isBC' φ _ := unit_isBC_aux φ

variable {A B : CommAlgCat.{0} k}

@[simp] lemma unit_obj (x : X A) : (unit X).obj x = ModuleCat.of A A := rfl

@[simp] lemma unit_map {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y)
    (r : A) : (unit X).map φ h r = φ r := rfl

@[simp] lemma pull_unit (f : X ⟶ Y) : (pull f).obj (unit Y) = unit X := rfl

end QC

end OAI.NumberTheory.Langlands.AG
