module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions
import Mathlib.Algebra.Algebra.Shrink

/-!
# Affinization

`X.toGamma : X ⟶ Spec X.gamma`, universal when `Small (unit X).Sec`. To discharge
this condition e.g. for schemes, see `OAI.NumberTheory.Langlands.AG.Small`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Langlands.AG.Space

open QC

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {X Y Z : Space k}

/-- The homomorphism corresponding to a map into an affine. -/
def readFunctions (f : X ⟶ Spec A) : A →ₐ[k] (unit X).Sec where
  toFun r := {
    eval x := (f.app x).hom r
    naturality {B C x y} φ h := by
      change φ ((f.app x).hom r) = _
      rw [← h, f.naturality]
      rfl
  }
  map_zero' := Sec.ext fun _ x => map_zero (f.app x).hom
  map_one' := Sec.ext fun _ x => map_one (f.app x).hom
  map_add' _ _ := Sec.ext fun _ x => map_add (f.app x).hom _ _
  map_mul' _ _ := Sec.ext fun _ x => map_mul (f.app x).hom _ _
  commutes' _ := Sec.ext fun _ x => (f.app x).hom.commutes _

lemma eval_readFunctions (f : X ⟶ Spec A) (r : A) (x : X B) :
    (readFunctions f r).eval x = (f.app x).hom r := rfl

/-- Mapping into an affine by functions on X. -/
def writeFunctions (φ : A →ₐ[k] (unit X).Sec) : X ⟶ Spec A where
  app x := CommAlgCat.ofHom ((Sec.evalAlgHom x).comp φ)
  naturality ψ x := by
    apply CommAlgCat.hom_ext
    ext r
    exact (Sec.naturality_unit (φ r) ψ rfl).symm

lemma writeFunctions_app (φ : A →ₐ[k] (unit X).Sec) (x : X B) (r : A) :
    ((writeFunctions φ).app x).hom r = (φ r).eval x := rfl

/-- Universal property of an affine. -/
def readFunctionsEquiv (X : Space k) (A : CommAlgCat.{0} k) :
    (X ⟶ Spec A) ≃ (A →ₐ[k] (unit X).Sec) where
  toFun := readFunctions
  invFun := writeFunctions
  left_inv _ := rfl
  right_inv _ := rfl

lemma readFunctions_comp (f : X ⟶ Y) (g : Y ⟶ Spec A) :
    readFunctions (f ≫ g) = (Sec.pullAlgHom f).comp (readFunctions g) := rfl

lemma readFunctions_specMap (f : X ⟶ Spec B) (φ : A ⟶ B) :
    readFunctions (f ≫ Spec.map φ) = (readFunctions f).comp φ.hom := rfl

lemma injective_readFunctions :
    Injective (readFunctions (X := X) (A := A)) :=
  (readFunctionsEquiv X A).injective

variable (X)

lemma exists_gamma : ∃ (A : CommAlgCat.{0} k) (φ : A →ₐ[k] (unit X).Sec),
    Small.{0} (unit X).Sec → Bijective φ := by
  by_cases h : Small.{0} (unit X).Sec
  · let e := Shrink.algEquiv.{0} k (unit X).Sec
    exact ⟨CommAlgCat.of k _, e.toAlgHom, fun _ => e.bijective⟩
  · exact ⟨CommAlgCat.of k k, Algebra.ofId _ _, fun h' => (h h').elim⟩

/-- The algebra of functions on X, small (correct when functions are small). -/
def gamma : CommAlgCat.{0} k := (exists_gamma X).choose

/-- `X.gamma` as functions. -/
def gammaAlg : X.gamma →ₐ[k] (unit X).Sec :=
  (exists_gamma X).choose_spec.choose

/-- Affinization. -/
def toGamma : X ⟶ Spec X.gamma := writeFunctions X.gammaAlg

lemma toGamma_app (x : X A) (r : X.gamma) :
    (X.toGamma.app x).hom r = (X.gammaAlg r).eval x := rfl

lemma readFunctions_toGamma : readFunctions X.toGamma = X.gammaAlg := rfl

variable [Small.{0} (unit X).Sec]

lemma gammaAlg_bijective : Bijective X.gammaAlg :=
  (exists_gamma X).choose_spec.choose_spec inferInstance

/-- Identify Gamma with functions. -/
def gammaEquiv : X.gamma ≃ₐ[k] (unit X).Sec :=
  AlgEquiv.ofBijective _ (gammaAlg_bijective X)

lemma gammaEquiv_apply (r : X.gamma) : X.gammaEquiv r = X.gammaAlg r := rfl

variable {X}

/-- Algebra map on functions for a map into an affine. -/
def gammaLift (f : X ⟶ Spec A) : A ⟶ X.gamma :=
  CommAlgCat.ofHom (X.gammaEquiv.symm.toAlgHom.comp (readFunctions f))

@[simp] lemma gammaAlg_gammaLift (f : X ⟶ Spec A) (r : A) :
    X.gammaAlg ((gammaLift f).hom r) = readFunctions f r :=
  X.gammaEquiv.apply_symm_apply _

@[simp] lemma gammaLift_fac (f : X ⟶ Spec A) :
    X.toGamma ≫ Spec.map (gammaLift f) = f := by
  apply injective_readFunctions
  rw [readFunctions_specMap, readFunctions_toGamma]
  exact AlgHom.ext fun r => gammaAlg_gammaLift f r

@[simp] lemma gammaLift_toGamma (φ : A ⟶ X.gamma) :
    gammaLift (X.toGamma ≫ Spec.map φ) = φ := by
  ext r
  apply X.gammaAlg_bijective.injective
  rw [gammaAlg_gammaLift, readFunctions_specMap, readFunctions_toGamma]
  rfl

lemma toGamma_specMap_injective : Injective (fun φ : A ⟶ X.gamma => X.toGamma ≫ Spec.map φ) :=
  LeftInverse.injective (g := gammaLift) gammaLift_toGamma

/-- Map of algebras on Gamma. -/
def gammaMap (f : X ⟶ Y) : Y.gamma ⟶ X.gamma :=
  gammaLift (f ≫ Y.toGamma)

lemma gammaAlg_gammaMap (f : X ⟶ Y) (r : Y.gamma) :
    X.gammaAlg ((gammaMap f).hom r) = Sec.pullAlgHom f (Y.gammaAlg r) :=
  gammaAlg_gammaLift _ _

lemma toGamma_naturality (f : X ⟶ Y) :
    X.toGamma ≫ Spec.map (gammaMap f) = f ≫ Y.toGamma :=
  gammaLift_fac _

lemma gammaMap_id : gammaMap (𝟙 X) = 𝟙 X.gamma := by
  apply toGamma_specMap_injective
  simp [toGamma_naturality, Spec.map_id]

lemma gammaMap_comp [Small.{0} (unit Y).Sec] (f : X ⟶ Y) (g : Y ⟶ Z) :
    gammaMap (f ≫ g) = gammaMap g ≫ gammaMap f := by
  apply toGamma_specMap_injective
  dsimp only
  rw [toGamma_naturality, Spec.map_comp, ← Category.assoc, toGamma_naturality,
      Category.assoc, Category.assoc, toGamma_naturality]

end OAI.NumberTheory.Langlands.AG.Space
