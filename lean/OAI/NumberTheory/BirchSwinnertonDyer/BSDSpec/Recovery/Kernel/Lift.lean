module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Interpolate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.API
import Mathlib.MeasureTheory.Group.Integral

/-! Realize the interpolation kernel on the spectral side and bound its integral. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel


open MeasureTheory

def filterAt (b n T k : ℕ) : Fan.FilterOp :=
  (Fan.fan (b/16) (node b n T k))^[2]

def lift (b n T : ℕ) : Fan.FilterOp :=
  fun h z => ∑ k ∈ Finset.range (nodes b T), weight b n T k * filterAt b n T k h z

theorem enhance (b n T : ℕ) : Fan.Enhance (b/8) 2 (J b n T) (lift b n T) := by
  have h (k) : Fan.Enhance (b/8) 1 (bump b n T k) (filterAt b n T k) := by
    have e := (Fan.enhance (b/16) (node b n T k)).iterate 2
    rwa [abs_of_nonneg (by positivity), show (↑(2:ℕ)) * ((b:ℝ)/16) = b/8 by norm_num; ring] at e
  refine (Fan.Enhance.sum (Finset.range (nodes b T)) (weight b n T) (by positivity)
    (fun k _ => h k)).mono le_rfl ?_
  simpa using mass b n T

theorem integral_J {b : ℕ} (hb : 0 < b) (n T : ℕ) :
    Integrable (J b n T) ∧ (∫ x, ‖J b n T x‖) ≤ 128/b := by
  obtain ⟨hi, hi'⟩ := Fan.sinc_l2 (b/16) (by positivity)
  have h (k : ℕ) : Integrable (bump b n T k) := by
    unfold bump
    simp only [← Complex.ofReal_pow, sub_eq_add_neg]
    exact (hi.comp_add_right _).ofReal
  have h' (k : ℕ) : (∫ x, ‖bump b n T k x‖) ≤ 64/b := by
    simp only [bump, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_eq_add_neg]
    rw [integral_add_right_eq_self (fun t => Real.sinc (b / 16 * t)^2)]
    refine hi'.trans (le_of_eq ?_)
    ring
  let w (k) := weight b n T k
  have hw (k) := (h k).const_mul (w k)
  have ji : Integrable (J b n T) := integrable_finsetSum _ (fun k _ => hw k)
  refine ⟨ji, (integral_mono ji.norm
    (integrable_finsetSum (Finset.range (nodes b T)) (fun k _ => (hw k).norm))
    (fun x => norm_sum_le _ _)).trans ?_⟩
  rw [integral_finsetSum _ (fun k _ => (hw k).norm)]
  simp_rw [norm_mul, integral_const_mul]
  refine (Finset.sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_left (h' k) (norm_nonneg (w k)))).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (mass b n T) (by positivity)).trans (le_of_eq ?_)
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel
