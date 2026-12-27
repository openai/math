module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Hadamard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Reflection

/-!
# The factor clearing the endpoint poles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
open Complex Set MeasureTheory
open scoped ComplexConjugate Real

/-- The polynomial `(s(s-1))^n`. -/
def poleFactor (n : ℕ) : MFunc :=
  (linear 0 * linear 1)^n

variable (n : ℕ) {s : ℂ}

@[simp] theorem poleFactor_zero : poleFactor 0 = 1 := pow_zero _

@[simp] theorem poleFactor_apply (s : ℂ) : poleFactor n s = (s * (s-1))^n := by
  rw [poleFactor, pow_apply]
  congr 1
  by_cases h : s = 0
  · subst s
    rw [mul_comm, mul_apply_left (by simp)]
    simp
  · rw [mul_apply_left (by simp [h])]
    simp

theorem poleFactor_ord (s : ℂ) :
    (poleFactor n).ord s = (if s = 0 then n else 0 : ℤ) + (if s = 1 then n else 0) := by
  simp [poleFactor, mul_add, mul_ite]

theorem poleFactor_reg (h0 : s ≠ 0) (h1 : s ≠ 1) : (poleFactor n).ord s = 0 := by
  simp [poleFactor_ord,h0,h1]

theorem poleFactor_right (hs : 1 < s.re) : (poleFactor n).ord s = 0 :=
  poleFactor_reg n (by rintro rfl; norm_num at hs) (by rintro rfl; simp at hs)

theorem poleFactor_had : (poleFactor n).Had :=
  ((Had.of_linear (by simp)).mul (.of_linear (by simp))).pow n

theorem poleFactor_fe : (poleFactor n).FE := by
  refine FE.of_equation 1 (by simp) fun z => ?_
  simp
  congr 1
  ring

theorem poleFactor_log (hs : 1 < s.re) :
    logDeriv (poleFactor n) s = n * (s⁻¹ + (s-1)⁻¹) := by
  have h0 : (linear 0).ord s = 0 := by
    have : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [this]
  have h1 : (linear 1).ord s = 0 := by
    have : s ≠ 1 := by rintro rfl; simp at hs
    simp [this]
  have h := log_zpow (poleFactor_right 1 hs) (n : ℤ)
  rw [poleFactor, pow_one, zpow_natCast, log_mul h0 h1] at h
  simpa [poleFactor] using h

theorem poleFactor_sum (H : ℂ → ℂ) :
    HasSum (fun a => ((poleFactor n).ord a : ℂ) * H a) (n * (H 0 + H 1)) := by
  have h (x : ℂ) : HasSum (fun a => if a = x then (n : ℂ) * H a else 0) (n * H x) := by
    simpa only [_root_.ite_true] using hasSum_single (f := fun a => if a = x then (n : ℂ) * H a else 0) x
      (fun a ha => _root_.ite_eq_right ha)
  rw [mul_add]
  exact ((h 0).add (h 1)).congr_fun fun a => by
    simp [poleFactor_ord, add_mul, ite_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
