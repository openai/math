module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

/-! # Absolute schemes, dealing with noncanonical ℤ-algebras

`spec R` uses canonical ℤ-algebra; `aff R` names it.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

abbrev aff (R : Type) [CommRing R] : CommAlgCat ℤ := CommAlgCat.of ℤ R

variable {A B C : CommAlgCat.{0} ℤ}

lemma aff_eq (A : CommAlgCat.{0} ℤ) : aff A = A := by
  exact congrArg (@CommAlgCat.of ℤ _ A A.commRing)
    (Subsingleton.elim _ A.algebra)

@[elab_as_elim]
def affCases {motive : CommAlgCat.{0} ℤ → Sort*} (A : CommAlgCat.{0} ℤ)
    (ofAff : ∀ (R : Type) [CommRing R], motive (aff R)) : motive A :=
  aff_eq A ▸ ofAff A

def ofRingMap (f : A →+* B) : A ⟶ B := CommAlgCat.ofHom {
  __ := f
  commutes' z := DFunLike.congr_fun (RingHom.ext_int (f.comp (algebraMap ℤ A)) _) z }

@[simp] lemma ofRingMap_apply (f : A →+* B) (x : A) : ofRingMap f x = f x := rfl

@[simp] lemma ofRingMap_hom (f : A ⟶ B) : ofRingMap f.hom.toRingHom = f := rfl

lemma ofRingMap_comp (f : A →+* B) (g : B →+* C) :
    ofRingMap (g.comp f) = ofRingMap f ≫ ofRingMap g := rfl

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

lemma sp_eq_ofRingMap (f : R →+* S) : sp f = Spec.map (ofRingMap f) := rfl

def ringOfSpec (f : spec S ⟶ spec R) : R →+* S :=
  (show aff R ⟶ aff S from f.app (𝟙 _)).hom.toRingHom

@[simp] lemma ringOfSpec_sp (f : R →+* S) : ringOfSpec (sp f) = f := rfl

@[simp] lemma sp_ringOfSpec (f : spec S ⟶ spec R) : sp (ringOfSpec f) = f :=
  ofPoint_app_id f

lemma sp_injective' : Function.Injective (sp (R := R) (S := S)) :=
  Function.LeftInverse.injective ringOfSpec_sp

@[simp] lemma ringOfSpec_id : ringOfSpec (𝟙 (spec R)) = RingHom.id R := rfl

lemma ringOfSpec_comp (f : spec T ⟶ spec S) (g : spec S ⟶ spec R) :
    ringOfSpec (f ≫ g) = (ringOfSpec f).comp (ringOfSpec g) :=
  sp_injective' (by rw [sp_comp, sp_ringOfSpec, sp_ringOfSpec, sp_ringOfSpec])

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
