module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import OAI.NumberTheory.Langlands.AG.SpaceBaseChange

/-!
# Changing the base ring for quasi-coherent modules
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]
  (σ : k →+* l) (τ : l →+* m)
  {X Y : Space k}

/-- Base change via precomposition -/
def baseChange : QC X ⥤ QC (X.baseChange σ) where
  obj M := {
    obj x := M.obj x
    map φ h := M.map (restrictMap σ φ) h
    map_add' φ h := M.map_add' (restrictMap σ φ) h
    map_smul' φ h := M.map_smul' (restrictMap σ φ) h
    map_id x := M.map_id x
    map_map φ ψ := M.map_map (restrictMap σ φ) (restrictMap σ ψ)
    isBC' φ h := @QC.isBC' _ _ _ M _ _ _ _ (restrictMap σ φ) h
  }
  map f := {
    app x := f.app x
    app_add x := f.app_add x
    app_smul x := f.app_smul x
    naturality φ h := f.naturality (restrictMap σ φ) h
  }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma baseChange_id : baseChange (X := X) (.id k) = 𝟭 _ := rfl
lemma baseChange_comp :
    baseChange (X := X) (τ.comp σ) = baseChange σ ⋙ baseChange τ := rfl

lemma pull_baseChange (f : X ⟶ Y) :
    pull f ⋙ baseChange σ = baseChange σ ⋙ pull (f.baseChange σ) := rfl


variable {M N : QC X} {A B : CommAlgCat.{0} l} {x : X.baseChange σ A} {y : X.baseChange σ B}

lemma baseChange_obj_obj : ((baseChange σ).obj M).obj x = M.obj x := rfl

lemma baseChange_obj_map (φ : A ⟶ B) (h : (X.baseChange σ).map φ x = y) :
    ((baseChange σ).obj M).map φ h = M.map (restrictMap σ φ) h := rfl

lemma baseChange_map_app (f : M ⟶ N) : ((baseChange σ).map f).app x = f.app x := rfl

end OAI.NumberTheory.Langlands.AG.QC
