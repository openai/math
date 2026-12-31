module

public import OAI.NumberTheory.Langlands.TimeGroup
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Characters on the time line

`timeChar t x` has positive sign, consistent with `angFT`.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open Complex
open scoped ComplexConjugate

/-- Possibly non-unitary continuous exponential. -/
def timeExp (s : ℂ) : Multiplicative ℝ →ₜ* ℂ where
  toFun x := exp (s * x.toAdd)
  map_one' := by simp
  map_mul' := by simp [mul_add, exp_add]
  continuous_toFun := by fun_prop

lemma timeExp_apply (s : ℂ) (x : Multiplicative ℝ) :
    timeExp s x = exp (s * x.toAdd) := rfl

lemma timeExp_injective : Function.Injective timeExp := by
  have hd (s : ℂ) : HasDerivAt (fun x : ℝ => timeExp s (.ofAdd x)) s 0 := by
    simpa [timeExp_apply] using
      (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul s).cexp
  intro s t h
  have hs := hd s
  rw [h] at hs
  exact hs.unique (hd t)

/-- Positive-exponent unitary character at angular frequency `t`. -/
def timeChar (t : ℝ) : Multiplicative ℝ →ₜ* ℂ :=
  timeExp (I * t)

lemma timeChar_apply (t : ℝ) (x : Multiplicative ℝ) :
    timeChar t x = exp (I * t * x.toAdd) := rfl

lemma timeChar_injective : Function.Injective timeChar :=
  fun _ _ h => ofReal_injective (mul_left_cancel₀ I_ne_zero (timeExp_injective h))

@[simp] lemma norm_timeChar (t : ℝ) (x : Multiplicative ℝ) : ‖timeChar t x‖ = 1 := by
  simp [timeChar_apply, norm_exp]

@[simp] lemma timeChar_ne_zero (t : ℝ) (x : Multiplicative ℝ) : timeChar t x ≠ 0 :=
  exp_ne_zero _

@[simp] lemma timeChar_zero_apply (x : Multiplicative ℝ) : timeChar 0 x = 1 := by
  simp [timeChar_apply]

lemma timeChar_add_apply (s t : ℝ) (x : Multiplicative ℝ) :
    timeChar (s + t) x = timeChar s x * timeChar t x := by
  simp only [timeChar_apply, ofReal_add, mul_add, add_mul, exp_add]

lemma timeChar_inv (t : ℝ) (x : Multiplicative ℝ) :
    timeChar t (x⁻¹) = timeChar (-t) x := by simp [timeChar_apply]

@[simp] lemma conj_timeChar (t : ℝ) (x : Multiplicative ℝ) :
    conj (timeChar t x) = timeChar (-t) x := by simp [timeChar_apply, ← exp_conj]

@[simp] lemma timeChar_neg_mul (t : ℝ) (x : Multiplicative ℝ) :
    timeChar (-t) x * timeChar t x = 1 := by simp [← timeChar_add_apply]

@[simp] lemma timeChar_mul_neg (t : ℝ) (x : Multiplicative ℝ) :
    timeChar t x * timeChar (-t) x = 1 := by simp [← timeChar_add_apply]

end OAI.Analysis.Langlands
