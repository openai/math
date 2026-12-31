module

public import Mathlib.Algebra.Algebra.Rat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refinement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Cycles
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Intertwines

/-!
# Algebra over the rationals

In the geometry we work with correspondences over the rationals.
All intertwiners are spanned by rational matrices `Built` by explicit
operations. We will associate correspondences to rational intertwiners
and extend their action by linearity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

section

variable {n : ℕ} {E : Type} {A B C A' B' : Word n E} {θ : Equiv.Perm E}

section

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- Map rational coefficients. -/
def qmap : Mat A B ℚ →ₗ[ℚ] Mat A B R where
  toFun f := f.map (algebraMap ℚ R)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by
    ext; simp [Algebra.smul_def]

lemma qmap_apply (f : Mat A B ℚ) (i j) : qmap R f i j = algebraMap ℚ R (f i j) := rfl

lemma qmap_one : qmap R (1 : Mat A A ℚ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma qmap_mul (f : Mat B C ℚ) (g : Mat A B ℚ) :
    qmap R (f * g) = qmap R f * qmap R g := Matrix.map_mul ..

lemma qmap_tensor (f : Mat A B ℚ) (g : Mat A' B' ℚ) :
    qmap R (tensor f g) = tensor (qmap R f) (qmap R g) :=
  map_tensor ..

lemma qmap_transpose (f : Mat A B ℚ) : qmap R fᵀ = (qmap R f)ᵀ := rfl
lemma qmap_rename (θ : E → E) (f : Mat A B ℚ) :
    qmap R (rename θ f) = rename θ (qmap R f) := rfl

lemma qmap_swap : qmap R (swap A B) = swap A B := map_swap ..

lemma qmap_cup : qmap R (cup A) = cup A := map_cup ..

lemma qmap_refineStep [NeZero n] (s : Step n E) :
    qmap R (refineStep s) = refineStep s := map_refineStep ..

end

/-- Construction of rational intertwiners. -/
inductive Built [NeZero n] : ∀ {A B : Word n E}, Mat A B ℚ → Prop
  | zero {A B : Word n E} : Built (0 : Mat A B ℚ)
  | add {A B : Word n E} {f g : Mat A B ℚ} : Built f → Built g → Built (f + g)
  | smul {A B : Word n E} (c : ℚ) {f : Mat A B ℚ} : Built f → Built (c • f)
  | one {A : Word n E} : Built (1 : Mat A A ℚ)
  | mul {A B C : Word n E} {f : Mat B C ℚ} {g : Mat A B ℚ} : Built f → Built g → Built (f * g)
  | tensor {A B C D : Word n E} {f : Mat A B ℚ} {g : Mat C D ℚ} : Built f → Built g → Built (tensor f g)
  | transpose {A B : Word n E} {f : Mat A B ℚ} : Built f → Built fᵀ
  | swap (σ τ : E) (d e) : Built (swap [thin n σ d] [thin n τ e])
  | cup (σ : E) : Built (cup [thin n σ true])
  | refineStep (s : Step n E) : Built (refineStep s)

lemma Built.intertwines [NeZero n] (R : Type) [CommRing R] [Algebra ℚ R]
    {f : Mat A B ℚ} (hf : Built f) : Intertwines (qmap R f) := by
  induction hf with
  | zero => rw [map_zero]; exact intertwines_zero
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | smul c _ ih =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul R c]
    exact ih.smul _
  | one => rw [qmap_one]; exact intertwines_one
  | mul _ _ ih ik => rw [qmap_mul]; exact ih.mul ik
  | tensor _ _ ih ik => rw [qmap_tensor]; exact ih.tensor ik
  | transpose _ ih => rw [qmap_transpose]; exact ih.transpose
  | swap => rw [qmap_swap]; exact intertwines_swap
  | cup => rw [qmap_cup]; exact intertwines_cup
  | refineStep => rw [qmap_refineStep]; exact intertwines_refineStep _

/-- Rational generation statement. -/
def GenerationQ : Prop :=
  ∀ (n : ℕ) [NeZero n] (E : Type) [Finite E] (A B : Word n E),
    (∀ f : Mat A B ℚ, Intertwines (qmap ℂ f) → Built f) ∧
    ∀ f : Mat A B ℂ, Intertwines f → f ∈ Submodule.span ℂ ((qmap ℂ) '' {g | Built g})

end

universe u

variable {n : ℕ} {E : Type} {θ : Equiv.Perm E}

/-- It's enough for the cycle action to be given over the rationals,
with laws applied to intertwiners. -/
structure RationalOps (S : Rotating.{u} n E θ) where
  op : ∀ {A B}, Mat A B ℚ →+ S.space A →ₗ[ℂ] S.space B
  one (A) : op (1 : Mat A A ℚ) = LinearMap.id
  mul {A B C} {f : Mat B C ℚ} {g : Mat A B ℚ} :
    Intertwines (qmap ℂ f) → Intertwines (qmap ℂ g) → op (f * g) = (op f).comp (op g)
  rotate {A A' B B'} {f : Mat A A' ℚ} {g : Mat B B' ℚ} :
    Intertwines (qmap ℂ f) → Intertwines (qmap ℂ g) →
      ∀ x, S.rotate A' B' (op (tensor f g) x) =
        op (tensor (rename θ g) f) (S.rotate A B x)

/-- Action of the intertwiners. Similar to `Cycles`, for prescribed
spaces and rotations. -/
structure ComplexOps (S : Rotating.{u} n E θ) where
  law : S.Law
  op : ∀ {A B}, Mat A B ℂ →ₗ[ℂ] S.space A →ₗ[ℂ] S.space B
  one (A) : op (1 : Mat A A ℂ) = LinearMap.id
  mul {A B C} {f : Mat B C ℂ} {g : Mat A B ℂ} :
    Intertwines f → Intertwines g → op (f * g) = (op f).comp (op g)
  rotate {A A' B B'} {f : Mat A A' ℂ} {g : Mat B B' ℂ} :
    Intertwines f → Intertwines g →
      ∀ x, S.rotate A' B' (op (tensor f g) x) =
        op (tensor (rename θ g) f) (S.rotate A B x)

def ComplexOps.cycles {S : Rotating.{u} n E θ} (c : ComplexOps S) : Cycles.{u} n E θ :=
  ⟨S, c.law, c.op, c.one, c.mul, c.rotate⟩

def ActionExtension : Prop :=
  ∀ (n : ℕ) [NeZero n] (E : Type) [Finite E] (θ : Equiv.Perm E)
    (S : Rotating.{u} n E θ), S.Law → ∀ r : RationalOps S,
      ∃ c : ComplexOps S, ∀ (A B) (f : Mat A B ℚ), c.op (qmap ℂ f) = r.op f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
