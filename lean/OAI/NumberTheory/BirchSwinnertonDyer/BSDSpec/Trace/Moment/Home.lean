module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AllDefs

/-! # Converting the complex Hom -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian BSD.Common CategoryTheory
open scoped TensorProduct RepNotation

variable {K : Type} [Field K]

lemma compC_tmul {A B C : Points K} (x y : ℂ) (f : A ⟶ B) (g : B ⟶ C) :
    Points.compC (x ⊗ₜ f) (y ⊗ₜ g) = (x * y) ⊗ₜ (f ≫ g) :=
  rfl

lemma compC_id {A B : Points K} (f : A.HomC B) :
    Points.compC f ((1 : ℂ) ⊗ₜ 𝟙 B) = f := by
  induction f using _root_.TensorProduct.inductionOn with
  | add _ _ ih jh => simp [ih, jh]
  | tmul => simp [compC_tmul]

lemma compC_id' {A B : Points K} (f : A.HomC B) :
    Points.compC ((1 : ℂ) ⊗ₜ 𝟙 A) f = f := by
  induction f using _root_.TensorProduct.inductionOn with
  | add _ _ ih jh => simp [ih, jh]
  | tmul => simp [compC_tmul]

lemma cornerMap_one (A B : Points K) :
    A.cornerMap B 1 1 = LinearMap.id := by
  apply LinearMap.ext
  intro f
  exact (compC_id _).trans (compC_id' f)

variable (A B : GS K)

def home : A.spec.HomC B.spec ≃ₗ[ℂ] ℂ ⊗[ℤ] (A ⟶ B) :=
  TensorProduct.AlgebraTensorModule.congr (.refl ..) (homLinearEquiv A B)

lemma home_tmul (x : ℂ) (f : A.spec ⟶ B.spec) :
    home A B (x ⊗ₜ f) = x ⊗ₜ (Points.homEquiv A B f) :=
  rfl

lemma home_comp (C : GS K) (f : A.spec.HomC B.spec) (g : B.spec.HomC C.spec) :
    home A C (Points.compC f g) =
      tcomp (home B C g) (home A B f) := by
  induction f using _root_.TensorProduct.inductionOn with
  | add _ _ ih jh => simp [ih, jh]
  | tmul x f =>
    induction g using _root_.TensorProduct.inductionOn with
    | add _ _ ih jh => simp [ih, jh]
    | tmul y g =>
      rw [compC_tmul, home_tmul, home_tmul, home_tmul, tcomp_tmul, mul_comm]
      rfl

lemma home_coeff (e : A.spec.Coeff) :
    home A A (endAsHom e) = endAsHom (coeffEquiv A e) := by
  induction e using _root_.TensorProduct.inductionOn with
  | add _ _ ih jh => simp [ih, jh]
  | tmul => rfl

lemma spec_homDim : A.spec.homDim B.spec = Module.finrank ℤ (A ⟶ B) :=
  (homLinearEquiv A B).finrank_eq

variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

def realized : A.spec.HomC B.spec →ₗ[ℂ] (A.ρVC ℓ →ᵣ B.ρVC ℓ) :=
  A.vpcHom B ℓ ∘ₗ (home A B).toLinearMap

lemma realized_comp (C : GS K) (f : A.spec.HomC B.spec) (g : B.spec.HomC C.spec) :
    realized A C ℓ (Points.compC f g) =
      (realized B C ℓ g).comp (realized A B ℓ f) := by
  change A.vpcHom C ℓ (home A C (Points.compC f g)) = _
  rw [home_comp, GS.vpcHom_tcomp]
  rfl

lemma realized_coeff (e : A.spec.Coeff) :
    (realized A A ℓ (endAsHom e)).toLinearMap = A.actVpC ℓ (coeffEquiv A e) := by
  change (A.vpcHom A ℓ (home A A (endAsHom e))).toLinearMap = _
  rw [home_coeff, GS.vpcHom_endAsHom]

lemma realized_tmul (x : ℂ) (f : A.spec ⟶ B.spec) :
    (realized A B ℓ (x ⊗ₜ f)).toLinearMap =
      x • (Points.homEquiv A B f).onVpC ℓ :=
  GS.vpcHom_tmul ℓ x (Points.homEquiv A B f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
