module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Coefficient extension for graded algebras

We put the new scalars on the *left*.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open scoped TensorProduct

variable {K : Type} [CommRing K] (S : Type) [CommRing S] [Algebra K S]

section Bilin
open TensorProduct.AlgebraTensorModule

variable {M N P : Type*}
  [AddCommMonoid M] [Module K M]
  [AddCommMonoid N] [Module K N]
  [AddCommMonoid P] [Module K P]

def baseChange₂ (f : M →ₗ[K] N →ₗ[K] P) :
    S ⊗[K] M →ₗ[S] S ⊗[K] N →ₗ[S] S ⊗[K] P :=
  TensorProduct.curry (((TensorProduct.lift f).baseChange S).comp
    (distribBaseChange K S M N).symm.toLinearMap)

@[simp]
lemma baseChange₂_tmul (f : M →ₗ[K] N →ₗ[K] P) (x : M) (y : N) (a b : S) :
    baseChange₂ S f (a ⊗ₜ x) (b ⊗ₜ y) = (a * b) ⊗ₜ f x y := by
  simp [baseChange₂]

end Bilin

namespace GAlg

variable (A : GAlg K)

def baseChange : GAlg S where
  V i := S ⊗[K] A i
  one := 1 ⊗ₜ A.one
  cup := fun {_ _ _} e => baseChange₂ S (A.cup e)
  one_cup e x := by induction x <;> simp_all
  cup_one e x := by induction x <;> simp_all
  cup_assoc e d g x y z := by
    induction x with
    | add _ _ h h' => simpa using congrArg₂ (· + ·) h h'
    | tmul a x =>
      induction y with
      | add _ _ h h' => simpa using congrArg₂ (· + ·) h h'
      | tmul b y =>
        induction z with
        | add _ _ h h' => simpa using congrArg₂ (· + ·) h h'
        | tmul => simp [mul_assoc, A.cup_assoc e d g]
  cup_comm e x y := by
    induction x with
    | add _ _ h h' => simpa using congrArg₂ (· + ·) h h'
    | tmul a x =>
      induction y with
      | add _ _ h h' => simpa using congrArg₂ (· + ·) h h'
      | tmul b y =>
        simp only [baseChange₂_tmul]
        rw [A.cup_comm, mul_comm a b, TensorProduct.tmul_smul]

variable {i j k : ℕ}

def inc : A i →+ A.baseChange S i :=
  (TensorProduct.mk K S (A i) 1).toAddMonoidHom

lemma smul_inc (a : S) (x : A i) :
    a • A.inc S x = a ⊗ₜ[K] x := by
  change a • ((1 : S) ⊗ₜ[K] x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

lemma inc_smul (a : K) (x : A i) : A.inc S (a • x) = (algebraMap K S a) • A.inc S x := by
  rw [smul_inc]
  change (1 : S) ⊗ₜ[K] (a • x) = _
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

@[simp]
lemma inc_one : A.inc S A.one = (A.baseChange S).one := rfl

@[simp]
lemma inc_cup (e : i + j = k) (x : A i) (y : A j) :
    A.inc S (A.cup e x y) = (A.baseChange S).cup e (A.inc S x) (A.inc S y) := by
  simpa only [mul_one] using! (baseChange₂_tmul S (A.cup e) x y 1 1).symm

@[simp]
lemma inc_pow (x : A i) (m : ℕ) :
    A.inc S (A.pow x m) = (A.baseChange S).pow (A.inc S x) m := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [pow_succ, pow_succ, inc_cup, ih]

variable {S A}

@[elab_as_elim]
lemma baseChange_induction {motive : A.baseChange S i → Prop}
    (inc : ∀ y, motive (A.inc S y))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (a : S) x, motive x → motive (a • x))
    (x : A.baseChange S i) : motive x := by
  refine TensorProduct.inductionOn x ?_ add
  · intro a y
    have h := smul a _ (inc y)
    rw [smul_inc] at h
    exact h

variable (S) {B C : GAlg K}

def Hom.baseChange (f : A.Hom B) : (A.baseChange S).Hom (B.baseChange S) where
  f i := (f i).baseChange S
  map_one := by
    change (f 0).baseChange S (1 ⊗ₜ A.one) = 1 ⊗ₜ B.one
    simp
  map_cup {i j k} e x y := by
    change S ⊗[K] A i at x
    change S ⊗[K] A j at y
    change (f _).baseChange S (baseChange₂ S (A.cup e) x y) =
      baseChange₂ S (B.cup e) ((f _).baseChange S x) ((f _).baseChange S y)
    induction x with
    | add _ _ h h' => simp [h, h']
    | tmul =>
      induction y with
      | add _ _ h h' => simpa using congrArg₂ (· + ·) h h'
      | tmul => simp

@[simp]
lemma Hom.baseChange_inc (f : A.Hom B) (x : A i) :
    f.baseChange S i (A.inc S x) = B.inc S (f i x) :=
  LinearMap.baseChange_tmul ..

@[simp]
lemma Hom.baseChange_id (A : GAlg K) :
    (id A).baseChange S = id _ :=
  Hom.ext (funext fun _ => LinearMap.baseChange_id)

@[simp]
lemma Hom.baseChange_comp (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).baseChange S = (g.baseChange S).comp (f.baseChange S) :=
  Hom.ext (funext fun _ => LinearMap.baseChange_comp _ _)

end GAlg
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
