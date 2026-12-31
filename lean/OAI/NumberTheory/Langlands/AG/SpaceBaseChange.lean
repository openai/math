module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic

/-!
# Changing the base ring
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]
  (σ : k →+* l) (τ : l →+* m)

/-- Restrict scalars on a commutative algebra. We transport the smul
along σ so this preserves identity definitionally. -/
def restrictAlg (A : CommAlgCat.{0} l) : CommAlgCat.{0} k :=
  letI : Algebra k A := {
    smul r x := σ r • x
    algebraMap := (algebraMap l A).comp σ
    commutes' _ _ := mul_comm _ _
    smul_def' r x := Algebra.smul_def (σ r) x
  }
  CommAlgCat.of k A

lemma coe_restrictAlg (A : CommAlgCat.{0} l) :
    (restrictAlg σ A : Type) = A := rfl

lemma restrictAlg_id (A : CommAlgCat.{0} k) :
    restrictAlg (.id k) A = A := rfl

lemma restrictAlg_comp (A : CommAlgCat.{0} m) :
    restrictAlg (τ.comp σ) A = restrictAlg σ (restrictAlg τ A) := rfl

variable {A B C : CommAlgCat.{0} l}

/-- Restrict scalars on a hom -/
def restrictMap (φ : A ⟶ B) : restrictAlg σ A ⟶ restrictAlg σ B :=
  ConcreteCategory.ofHom (C := CommAlgCat k) {
    toRingHom := φ.hom.toRingHom
    commutes' r := φ.hom.commutes (σ r)
  }

@[simp] lemma restrictMap_apply (φ : A ⟶ B) (x : A) :
    restrictMap σ φ x = φ x := rfl


@[simp] lemma restrictMap_id :
    restrictMap σ (𝟙 A) = 𝟙 _ := rfl

@[simp] lemma restrictMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    restrictMap σ (φ ≫ ψ) = restrictMap σ φ ≫ restrictMap σ ψ := rfl

namespace Space

/-- Base change via precomposition -/
@[simps]
def baseChange (X : Space k) : Space l where
  obj A := X (restrictAlg σ A)
  map φ := X.map (restrictMap σ φ)
  map_id x := X.map_id x
  map_comp _ _ _ := by simp

lemma baseChange_id (X : Space k) :
    X.baseChange (.id k) = X := rfl

lemma baseChange_comp (X : Space k) :
    X.baseChange (τ.comp σ) = (X.baseChange σ).baseChange τ := rfl

variable {X Y Z : Space k}

/-- Base change of a morphism -/
@[simps]
def Hom.baseChange (f : X ⟶ Y) : X.baseChange σ ⟶ Y.baseChange σ where
  app := f.app
  naturality _ _ := f.naturality _ _

@[simp] lemma Hom.baseChange_id :
    Hom.baseChange σ (𝟙 X) = 𝟙 _ := rfl

@[simp] lemma Hom.baseChange_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).baseChange σ = f.baseChange σ ≫ g.baseChange σ := rfl

/-- Base change functor -/
@[simps obj map]
def baseChangeFunctor : Space k ⥤ Space l where
  obj := baseChange σ
  map := Hom.baseChange σ
  map_id _ := rfl
  map_comp _ _ := rfl

end Space
end OAI.NumberTheory.Langlands.AG
