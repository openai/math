module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Radial estimates for the cusp Kähler metric and a Lipschitz exhaustion.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Cusp
open MeasureTheory Set Real
open scoped ContDiff

def scale (z : ℂ) := ‖z‖ ^ 2 * (1 + log ‖z‖ ^ 2)
def density (z : ℂ) := (scale z)⁻¹
def height (z : ℂ) := log (1 + log ‖z‖ ^ 2)

variable {z : ℂ}

lemma scale_pos (hz : z ≠ 0) : 0 < scale z := by unfold scale; positivity
lemma density_pos (hz : z ≠ 0) : 0 < density z := inv_pos.mpr (scale_pos hz)
lemma height_nonneg (z : ℂ) : 0 ≤ height z := log_nonneg (by nlinarith)

lemma scale_cont : Continuous scale := by
  unfold scale
  simp only [mul_add, mul_one, ← mul_pow]
  exact (continuous_norm.pow 2).add ((continuous_mul_log.comp continuous_norm).pow 2)

lemma density_cd (hz : z ≠ 0) : ContDiffAt ℝ ∞ density z := by
  have hn : ContDiffAt ℝ ∞ norm z := contDiffAt_norm ℝ hz
  exact ((hn.pow _).mul (contDiffAt_const.add
    ((hn.log (norm_ne_zero_iff.mpr hz)).pow _))).inv (scale_pos hz).ne'

lemma height_cd (hz : z ≠ 0) : ContDiffAt ℝ ∞ height z := by
  have hn : ContDiffAt ℝ ∞ norm z := contDiffAt_norm ℝ hz
  have hp : 1 + log ‖z‖ ^ 2 ≠ 0 := by positivity
  exact (contDiffAt_const.add ((hn.log (norm_ne_zero_iff.mpr hz)).pow _)).log hp

lemma density_integrable : Integrable density := by
  refine (integrable_fun_norm_addHaar (E := ℂ) volume
    (f := fun r => (r ^ 2 * (1 + log r ^ 2))⁻¹)).mpr ?_
  have h := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (s := Ioi 0) (f' := fun r => r⁻¹) measurableSet_Ioi
    (fun r hr => (hasDerivAt_log (mem_Ioi.mp hr).ne').hasDerivWithinAt)
    strictMonoOn_log.monotoneOn _).mp integrable_inv_one_add_sq.integrableOn
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  have hp := mem_Ioi.mp hr
  dsimp only
  norm_num [Complex.finrank_real_complex]
  field_simp

lemma height_proper (c : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ z, z ≠ 0 → height z ≤ c → ‖z‖ ≤ M ∧ ‖z⁻¹‖ ≤ M := by
  refine ⟨exp (exp c), by positivity, fun z hz h => ?_⟩
  have hp : 0 < 1 + log ‖z‖ ^ 2 := by positivity
  have h' := (log_le_iff_le_exp hp).mp h
  have hz' := norm_pos_iff.mpr hz
  rw [norm_inv, ← log_le_iff_le_exp hz', ← log_le_iff_le_exp (inv_pos.mpr hz'), log_inv]
  constructor <;> nlinarith

lemma height_diff (hz : z ≠ 0) (v : ℂ) :
    ‖fderiv ℝ height z v‖ ^ 2 ≤ 4 * (density z * ‖v‖ ^ 2) := by
  let r := ‖z‖
  let b := 1 + log r ^ 2
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hb : 0 < b := by unfold b; positivity
  have hn : DifferentiableAt ℝ norm z :=
    (contDiffAt_norm (n := 1) ℝ hz).differentiableAt (by simp)
  let d := 2 * log r * r⁻¹ / b
  have h : HasDerivAt (fun t => log (1 + log t ^ 2)) d r := by
    simpa [d, b] using ((((hasDerivAt_log hr.ne').pow 2).const_add 1).log hb.ne')
  have h' : HasFDerivAt height (d • fderiv ℝ norm z) z :=
    h.comp_hasFDerivAt z hn.hasFDerivAt
  have hv : ‖fderiv ℝ norm z v‖ ≤ ‖v‖ := by
    apply ((fderiv ℝ norm z).le_opNorm v).trans
    simpa using mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitz (x₀ := z) ℝ lipschitzWith_one_norm) (norm_nonneg v)
  rw [h'.fderiv, smul_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ← mul_assoc]
  apply mul_le_mul_of_nonneg _ (pow_le_pow_left₀ (norm_nonneg _) hv _)
    (sq_nonneg _) (sq_nonneg _)
  calc
    d ^ 2 = 4 * (log r ^ 2) / (r ^ 2 * b ^ 2) := by dsimp [d]; field_simp; ring
    _ ≤ 4 * b / (r ^ 2 * b ^ 2) := by gcongr; unfold b; linarith
    _ = 4 * density z := by change _ = 4 * (r ^ 2 * b)⁻¹; field_simp

end Cusp
end OAI.AlgebraicGeometry.Langlands.Betti
