module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot

-- internal

/-!
# Plane waves

Characters `wave ξ x = exp(i ξ·x)`. Normalization: integer frequencies
have periods `2π`, as needed on the torus.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

variable {d : ℕ}

@[simp]
theorem norm_wave (ξ x : X d) : ‖wave ξ x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem wave_comm (ξ x : X d) : wave ξ x = wave x ξ := by
  simp only [wave, dotProduct_comm ξ x]

@[simp]
theorem wave_zero (ξ : X d) : wave ξ 0 = 1 := by
  rw [wave, dotProduct_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

@[simp]
theorem wave_zero_left (x : X d) : wave 0 x = 1 := by
  rw [wave_comm, wave_zero]

theorem wave_add (ξ x y : X d) : wave ξ (x+y) = wave ξ x * wave ξ y := by
  simp only [wave, dotProduct_add, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem wave_add_left (ξ η x : X d) : wave (ξ+η) x = wave ξ x * wave η x := by
  rw [wave_comm, wave_add, wave_comm x ξ, wave_comm x η]

theorem wave_neg (ξ x : X d) : wave ξ (-x) = wave (-ξ) x := by
  rw [wave, wave, dotProduct_neg, neg_dotProduct]

theorem conj_wave (ξ x : X d) : conj (wave ξ x) = wave (-ξ) x := by
  simp [wave, ← Complex.exp_conj]

theorem wave_neg_mul (ξ x : X d) : wave (-ξ) x * wave ξ x = 1 := by
  rw [← wave_add_left, neg_add_cancel, wave_zero_left]

theorem wave_mul_neg (ξ x : X d) : wave ξ x * wave (-ξ) x = 1 := by
  rw [mul_comm, wave_neg_mul]

theorem wave_sub (ξ x y : X d) : wave ξ (x-y) = wave ξ x * wave (-ξ) y := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

theorem wave_sub_left (ξ η x : X d) : wave (ξ-η) x = wave ξ x * wave (-η) x := by
  rw [sub_eq_add_neg, wave_add_left]

theorem wave_smul (ξ : X d) (r : ℝ) (x : X d) : wave ξ (r • x) = wave (r • ξ) x := by
  rw [wave, wave, dotProduct_smul, smul_dotProduct]

@[simp]
theorem wave_step (k l : Z d) : wave (lat k) (step l) = 1 := by
  have h : dotProduct (lat k) (lat l) = (dotProduct k l : ℤ) := by
    simp only [dotProduct, lat, Int.cast_sum, Int.cast_mul]
  rw [wave, step, dotProduct_smul, h, smul_eq_mul]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I (dotProduct k l) using 2
  ring

theorem per_wave (k : Z d) : Per (wave (lat k)) := by
  intro x l
  rw [wave_add, wave_step, mul_one]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {f g : E → X d} {x : E}

@[fun_prop]
theorem contDiffAt_wave (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun x => wave (f x) (g x)) x := by
  change ContDiffAt ℝ k (fun x => Complex.exp (Complex.I *
    Complex.ofRealCLM (∑ i, f x i * g x i))) x
  fun_prop

@[fun_prop]
theorem contDiff_wave (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x => wave (f x) (g x)) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_wave hf.contDiffAt hg.contDiffAt

end

@[fun_prop]
theorem continuous_wave {E : Type*} [TopologicalSpace E] {f g : E → X d}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => wave (f x) (g x)) := by
  unfold wave dotProduct
  fun_prop

theorem continuous_wave_right (ξ : X d) : Continuous (wave ξ) :=
  continuous_wave continuous_const continuous_id

theorem contDiff_wave_right {k : ℕ∞ω} (ξ : X d) : ContDiff ℝ k (wave ξ) :=
  contDiff_wave contDiff_const contDiff_id

theorem pd_wave (i : Fin d) (ξ x : X d) :
    pd i (wave ξ) x = Complex.I * ξ i * wave ξ x := /-impl-/ by
  let M := Complex.I • Complex.ofRealCLM.comp (dotCLM _ ξ)
  have h : HasFDerivAt (wave ξ) (wave ξ x • M) x := M.hasFDerivAt.cexp
  rw [pd, h.fderiv, smul_apply]
  change wave ξ x * (Complex.I * ↑(dotProduct ξ (Pi.single i 1))) = _
  rw [dotProduct_single, mul_one, mul_comm]

theorem test_wave (k : Z d) : Test (wave (lat k)) :=
  ⟨per_wave k, contDiff_wave_right _⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
