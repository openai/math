module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

universe u

structure FinProb where
  Ω : Type u
  [fin : Fintype Ω]
  mass : Ω → ℝ
  pos : ∀ i, 0 < mass i
  unit : ∑ i, mass i = 1

attribute [instance] FinProb.fin

namespace FinProb
variable (P : FinProb)

/-- Finite expectation. -/
def E (f : P.Ω → ℝ) : ℝ := ∑ i, P.mass i * f i

lemma E_const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E, ← Finset.sum_mul, P.unit, one_mul]

lemma E_mono {f g : P.Ω → ℝ} (h : ∀ i, f i ≤ g i) : P.E f ≤ P.E g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.pos i).le

lemma E_add (f g : P.Ω → ℝ) : P.E (fun i => f i + g i) = P.E f + P.E g := by
  simp only [E, mul_add, Finset.sum_add_distrib]

lemma E_sub (f g : P.Ω → ℝ) : P.E (fun i => f i - g i) = P.E f - P.E g := by
  simp only [E, mul_sub, Finset.sum_sub_distrib]

lemma E_mul (f : P.Ω → ℝ) (c : ℝ) : P.E (fun i => f i * c) = P.E f * c := by
  simp only [E, Finset.sum_mul, mul_assoc]

lemma E_const_mul (c : ℝ) (f : P.Ω → ℝ) : P.E (fun i => c * f i) = c * P.E f := by
  simp only [mul_comm c, E_mul]

end FinProb
end OAI.NumberTheory.BSD.C05
