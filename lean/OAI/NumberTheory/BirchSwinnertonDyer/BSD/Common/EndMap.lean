module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Linear

/-!
# Transport coefficient endomorphisms

For when we have additive functors (or contravariant functors) carrying maps to maps,
we want to apply this also on endomorphisms with coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common

attribute [local instance 1100] intEndAlgebra

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {X : C} {Y : D}
variable {R : Type*} [CommRing R]

def endMap (f : (X ⟶ X) →+ (Y ⟶ Y)) : R ⊗[ℤ] End X →ₗ[R] R ⊗[ℤ] End Y :=
  (forgetEnd.symm.toAddMonoidHom.comp
    (f.comp forgetEnd.toAddMonoidHom)).toIntLinearMap.baseChange R

variable (f : (X ⟶ X) →+ (Y ⟶ Y))

theorem endMap_tmul (a : R) (x : End X) :
    endMap f (a ⊗ₜ x) = a ⊗ₜ forgetEnd.symm (f (forgetEnd x)) := rfl

theorem endMap_one (hf : f (𝟙 X) = 𝟙 Y) :
    endMap (R := R) f 1 = 1 := by
  change endMap f ((1 : R) ⊗ₜ (1 : End X)) = _
  rw [endMap_tmul, forgetEnd_one, hf]
  rfl

theorem endMap_mul (hf : ∀ x y, f (x ≫ y) = f x ≫ f y) (a b : R ⊗[ℤ] End X) :
    endMap f (a * b) = endMap f a * endMap f b := by
  induction a with
  | add _ _ hi hj => simp only [add_mul, map_add, hi, hj]
  | tmul =>
    induction b with
    | add _ _ hi hj => simp only [mul_add, map_add, hi, hj]
    | tmul =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, endMap_tmul, forgetEnd_mul, hf]
      rfl

theorem endMap_mul_rev (hf : ∀ x y, f (x ≫ y) = f y ≫ f x) (a b : R ⊗[ℤ] End X) :
    endMap f (a * b) = endMap f b * endMap f a := by
  induction a with
  | add _ _ hi hj => simp only [add_mul, mul_add, map_add, hi, hj]
  | tmul =>
    induction b with
    | add _ _ hi hj => simp only [mul_add, add_mul, map_add, hi, hj]
    | tmul =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, endMap_tmul, forgetEnd_mul, hf]
      rw [mul_comm]
      rfl

def endMapAlg (hf : f (𝟙 X) = 𝟙 Y) (hf' : ∀ x y, f (x ≫ y) = f x ≫ f y) :
    R ⊗[ℤ] End X →ₐ[R] R ⊗[ℤ] End Y :=
  .ofLinearMap _ (endMap_one f hf) (endMap_mul f hf')

variable {V : C → Type*} [∀ X, AddCommGroup (V X)] [∀ X, Module R (V X)]
variable {W : D → Type*} [∀ X, AddCommGroup (W X)] [∀ X, Module R (W X)]
variable (r : CoeffRealization R V) (s : CoeffRealization R W)

/-- Compatibility over the coefficients follows from compatibility with integral
endomorphisms. The direction is chosen for restriction of scalars and evaluation. -/
theorem endMap_comm (v : W Y →ₗ[R] V X)
    (h : ∀ a y, v (s.map (f a) y) = r.map a (v y))
    (e : R ⊗[ℤ] End X) (y : W Y) :
    v (s.endAct (endMap f e) y) = r.endAct e (v y) := by
  induction e with
  | add _ _ hi hj => simp [hi, hj]
  | tmul => simp [endMap_tmul, h]

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
