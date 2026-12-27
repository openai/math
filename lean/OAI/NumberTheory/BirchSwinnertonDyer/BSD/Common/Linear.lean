module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Acting with coefficient-extended morphisms

For a preadditive category, we need the coefficient extension `R ⊗[ℤ] (X ⟶ Y)`.
Keep this as a raw tensor product so that in particular the idempotents used in
statements lie in the ordinary algebra `R ⊗[ℤ] End X`. Here are composition (`tcomp`)
and extension to additive realizations (`CoeffRealization`).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace BSD.Common

variable {R : Type*} [CommRing R] {C : Type*} [Category* C] [Preadditive C]
/-- Locally use the canonical algebra for integer coefficients. The one from
`CategoryTheory.Linear` can cause instance synthesis for the tensor algebra to fail. -/
local instance (priority := 1100) intEndAlgebra (X : C) : Algebra ℤ (End X) :=
  Ring.toIntAlgebra _

variable {W X Y Z : C}

/-- Left after right (like multiplication in `End`, opposite order to `≫`). -/
def tcomp : R ⊗[ℤ] (Y ⟶ Z) →ₗ[R] R ⊗[ℤ] (X ⟶ Y) →ₗ[R] R ⊗[ℤ] (X ⟶ Z) :=
  (LinearMap.baseChangeHom ℤ R _ _ ∘ₗ (Linear.comp (S := ℤ) X Y Z).flip).liftBaseChange R

@[simp] theorem tcomp_tmul (a b : R) (f : Y ⟶ Z) (g : X ⟶ Y) :
    tcomp (a ⊗ₜ f) (b ⊗ₜ g) = (a * b) ⊗ₜ (g ≫ f) :=
  rfl

theorem tcomp_assoc
    (f : R ⊗[ℤ] (Y ⟶ Z)) (g : R ⊗[ℤ] (X ⟶ Y)) (h : R ⊗[ℤ] (W ⟶ X)) :
    tcomp (tcomp f g) h = tcomp f (tcomp g h) := by
  induction f with
  | add _ _ hi hj => simp [hi, hj]
  | tmul =>
    induction g with
    | add _ _ hi hj => simp [hi, hj]
    | tmul =>
      induction h with
      | add _ _ hi hj => simp only [map_add, hi, hj]
      | tmul => simp [mul_assoc]


@[simp] theorem tcomp_id (f : R ⊗[ℤ] (X ⟶ Y)) :
    tcomp f ((1 : R) ⊗ₜ 𝟙 X) = f := by
  induction f with
  | tmul => simp
  | add _ _ hi hj => simp [hi, hj]

@[simp] theorem id_tcomp (f : R ⊗[ℤ] (X ⟶ Y)) :
    tcomp ((1 : R) ⊗ₜ 𝟙 Y) f = f := by
  induction f with
  | tmul => simp
  | add _ _ hi hj => simp [hi, hj]

/-- `End X` viewed as a Hom. -/
def forgetEnd : End X ≃+ (X ⟶ X) :=
  AddEquiv.refl _

@[simp] theorem forgetEnd_one : forgetEnd (1 : End X) = 𝟙 X := rfl

theorem forgetEnd_mul (f g : End X) :
    forgetEnd (f * g) = forgetEnd g ≫ forgetEnd f := rfl

/-- Bridge as `End X` is not reducible to `X ⟶ X`. -/
def endAsHom : R ⊗[ℤ] End X ≃ₗ[R] R ⊗[ℤ] (X ⟶ X) :=
  LinearEquiv.refl _ _

@[simp] theorem endAsHom_tmul (x : R) (f : End X) :
    endAsHom (x ⊗ₜ f) = x ⊗ₜ forgetEnd f := rfl

@[simp] theorem endAsHom_one :
    endAsHom (1 : R ⊗[ℤ] End X) = (1 : R) ⊗ₜ 𝟙 X := rfl

theorem endAsHom_mul (f g : R ⊗[ℤ] End X) :
    endAsHom (f * g) = tcomp (endAsHom f) (endAsHom g) := by
  induction f with
  | add _ _ hi hj => simp [add_mul, hi, hj]
  | tmul =>
    induction g with
    | add _ _ hi hj => simp only [mul_add, map_add, hi, hj]
    | tmul => rw [Algebra.TensorProduct.tmul_mul_tmul]; rfl


/--
An additive realization over `R`. Equivalent to an additive functor to `ModuleCat R`; here
written unbundled in the objects to simplify defeq at use sites.
-/
structure CoeffRealization (R : Type*) [CommRing R]
    (V : C → Type*) [∀ X, AddCommGroup (V X)] [∀ X, Module R (V X)] where
  map : ∀ {X Y}, (X ⟶ Y) →+ (V X →ₗ[R] V Y)
  map_id : ∀ X, map (𝟙 X) = LinearMap.id
  map_comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map g ∘ₗ map f

namespace CoeffRealization

variable {V : C → Type*} [∀ X, AddCommGroup (V X)] [∀ X, Module R (V X)]
variable (r : CoeffRealization R V)

/-- Extended action. -/
def act : R ⊗[ℤ] (X ⟶ Y) →ₗ[R] (V X →ₗ[R] V Y) :=
  r.map.toIntLinearMap.liftBaseChange R

@[simp] theorem act_tmul (x : R) (f : X ⟶ Y) :
    r.act (x ⊗ₜ f) = x • r.map f := by simp [act]

theorem act_id : r.act ((1 : R) ⊗ₜ 𝟙 X) = LinearMap.id := by simp [r.map_id]

@[simp] theorem act_comp
    (f : R ⊗[ℤ] (Y ⟶ Z)) (g : R ⊗[ℤ] (X ⟶ Y)) :
    r.act (tcomp f g) = r.act f ∘ₗ r.act g := by
  induction f with
  | add _ _ hi hj => rw [map_add, LinearMap.add_apply, map_add, hi, hj, map_add,
      LinearMap.add_comp]
  | tmul =>
    induction g with
    | add _ _ hi hj => rw [map_add, map_add, hi, hj, map_add, LinearMap.comp_add]
    | tmul =>
      ext
      simp [r.map_comp, mul_smul]

/-- As an algebra hom on endomorphisms. -/
def endAct : R ⊗[ℤ] End X →ₐ[R] Module.End R (V X) :=
  AlgHom.ofLinearMap (r.act ∘ₗ endAsHom.toLinearMap)
    (by simp [r.map_id]; rfl)
    (by intro x y; simp [endAsHom_mul]; rfl)

theorem endAct_eq (f : R ⊗[ℤ] End X) :
    r.endAct f = r.act (endAsHom f) := rfl

@[simp] theorem endAct_tmul (x : R) (f : End X) :
    r.endAct (x ⊗ₜ f) = x • r.map (forgetEnd f) := by
  rw [endAct_eq, endAsHom_tmul, act_tmul]

end CoeffRealization

end BSD.Common

end
end OAI.NumberTheory.BirchSwinnertonDyer
