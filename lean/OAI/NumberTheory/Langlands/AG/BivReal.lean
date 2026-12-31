module

public import Mathlib.Algebra.Algebra.Rat

public import OAI.NumberTheory.Langlands.AG.Integrate
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Real bivariant cohomology -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
variable {X Y Z T U : C} {f : Y ⟶ X} {g : Z ⟶ Y}

abbrev ScalarReal (B : Type*) [CommRing B] [Algebra ℚ B] := ℝ ⊗[ℚ] B

abbrev RA (X : C) := ScalarReal (A X)

namespace RA

def of : A X →ₐ[ℚ] RA X := Algebra.TensorProduct.includeRight

def pull (f : Y ⟶ X) : RA X →ₐ[ℝ] RA Y :=
  Algebra.TensorProduct.map (.id ℝ ℝ) (A.pull f)

def integral (α : Op f) : RA Y →ₗ[ℝ] RA X :=
  α.integral.baseChange ℝ

@[simp] lemma pull_of (f : Y ⟶ X) (a : A X) :
    pull f (of a) = of (A.pull f a) := by rfl

@[simp] lemma integral_of (α : Op f) (a : A Y) :
    integral α (of a) = of (α.integral a) := by rfl


@[elab_as_elim] lemma induction {P : RA X → Prop} (x : RA X)
    (of' : ∀ a, P (of a))
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℝ) a, P a → P (r • a)) : P x := by
  refine TensorProduct.inductionOn x ?_ add
  intro r a
  simpa [of, TensorProduct.smul_tmul'] using smul r _ (of' a)

lemma pull_comp (g : Z ⟶ Y) (f : Y ⟶ X) (a : RA X) :
    pull (g ≫ f) a = pull g (pull f a) := by
  induction a using induction with
  | of' => simp [A.pull_comp]
  | add _ _ ih jh => simp [ih, jh]
  | smul _ _ ih => simp [ih]

lemma integral_pull_mul (α : Op f) (hf : BProper f) (a : RA X) (b : RA Y) :
    integral α (pull f a * b) = a * integral α b := by
  induction a using induction with
  | add _ _ ih jh => simp [add_mul, ih, jh]
  | smul _ _ ih => simp [ih]
  | of' =>
    induction b using induction with
    | add _ _ ih jh => simp [-pull_of, mul_add, ih, jh]
    | smul _ _ ih => simp [-pull_of, ih]
    | of' => rw [pull_of, ← map_mul, integral_of, integral_of, α.integral_pull_mul hf,
                 map_mul]

lemma integral_thenAs (α : Op f) (β : Op g) (hf : BProper f) (hg : BProper g)
    {h : Z ⟶ X} (e : g ≫ f = h) (c : RA Z) :
    integral (α.thenAs β e) c = integral α (integral β c) := by
  induction c using induction with
  | of' => simp [Op.integral_thenAs α β hf hg]
  | add _ _ ih jh => simp [ih, jh]
  | smul _ _ ih => simp [ih]

lemma pull_integral (α : Op f) (hf : BProper f)
    {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} (sq : IsPullback v p f u) (a : RA Y) :
    pull u (integral α a) = integral (α.base sq) (pull v a) := by
  induction a using induction with
  | of' => simp [α.pull_integral hf sq]
  | add _ _ ih jh => simp [ih, jh]
  | smul _ _ ih => simp [ih]

end RA
end OAI.NumberTheory.Langlands.AG
