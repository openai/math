module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.Thread
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric
import Mathlib.Tactic.LinearCombination

/-!
# The threading field is timelike for Schwarzschild
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread

set_option autoImplicit false
noncomputable section
open SmoothBranching

section
variable {ρ s b F : ℝ}

/- The shifted metric is -F dt² + 2s dt dx + b dx² + sphere.
   Far out and near horizon the shift s helps. Through the
   transition where s may vanish we use |speed| < F. -/

private lemma far (hlo : -(1/10) ≤ ρ) (hhi : ρ ≤ 1/5) (hF : F = ρ^2 * (1 - 2*ρ))
    (hs : s = 1 - F) (hb : b = 2 - F) :
    -F + 2*s*speed ρ + b * speed ρ ^ 2 < 0 := by
  have hF0 : 0 ≤ F :=
    hF.symm ▸ mul_nonneg (sq_nonneg _) (by linear_combination 2*hhi)
  have hv : speed ρ < 0 := speed_neg (lt_of_le_of_lt hhi (by norm_num))
  have hv1 : 0 < 1 + speed ρ := by unfold speed; linear_combination hlo / 4
  rw [hs,hb]
  linear_combination (1 + speed ρ)^2 * hF0 + 2 * mul_neg_of_neg_of_pos hv hv1

private lemma near (hlo : 38/100 ≤ ρ) (hhi : ρ ≤ 66/100) (hF : F = ρ^2 * (1 - 2*ρ))
    (hs : s = -1 + F) (hb : b = 2 - F) :
    -F + 2*s*speed ρ + b * speed ρ ^ 2 < 0 := by
  have hv : 0 < speed ρ := speed_pos (lt_of_lt_of_le (by norm_num) hlo)
  have hv1 : 0 < 1 - speed ρ := by unfold speed; linear_combination hhi / 4
  have h : 0 < F + 2 * speed ρ := by
    rw [hF]
    rcases le_total 0 (1 - 2*ρ) with hs' | hs'
    · linear_combination ρ^2 * hs' + 2 * hv
    have hu : ρ^2 ≤ 1/2 := le_trans
      (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 38/100).trans hlo) hhi 2)
      (by norm_num)
    unfold speed
    linear_combination mul_le_mul_of_nonpos_right hu hs' + hhi / 2
  rw [hs,hb]
  -- -(1-v)^2 (F+2v) - 2v²(1-v)
  linear_combination mul_pos (pow_pos hv1 2) h + 2 * speed ρ ^ 2 * hv1

private lemma transition (hlo : 1/5 ≤ ρ) (hhi : ρ ≤ 38/100)
    (hF : F = ρ^2 * (1 - 2*ρ)) (hs : s * speed ρ ≤ 0) (hb : s^2 + b*F = 1) :
    -F + 2*s*speed ρ + b * speed ρ ^ 2 < 0 := by
  have h1 : 0 < F - speed ρ := by
    rw [hF]
    unfold speed
    linear_combination 2 * (ρ - 6/100)^2 * hhi + 1516/10000 * hhi
  have h2 : 0 < F + speed ρ := by
    rw [hF]
    have hn : 0 ≤ 1 - 2*ρ := by linear_combination 2 * hhi
    unfold speed
    linear_combination mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hlo 2) hn +
      17/100 * hlo
  have hp : 0 < F := by linear_combination (h1 + h2) / 2
  apply lt_of_mul_lt_mul_left _ hp.le
  linear_combination mul_pos h1 h2 + 2 * F * hs + speed ρ ^ 2 * hb + sq_nonneg (s * speed ρ)

end

open Model

private lemma neg (ρ : ℝ) (hlo : -(1/10) ≤ ρ) (hhi : ρ ≤ 66/100) :
    -P 0 ρ + 2*s 0 ρ*speed ρ + b 0 ρ * speed ρ ^ 2 < 0 := by
  rcases le_total ρ (1/5) with hr | hr
  · exact far hlo hr (P_zero _) (s_far _ hr) (b_far _ hr)
  rcases le_total (38/100) ρ with ht | ht
  · exact near ht hhi (P_zero _) (s_inner _ ht) (b_inner _ ht)
  have hb : ρ ∈ band := ⟨lt_of_lt_of_le (by norm_num) hr, lt_of_le_of_lt ht (by norm_num)⟩
  apply transition hr ht (P_zero _) _ (profile zero_small ρ)
  rcases le_total ρ (1/4) with hv | hv
  · exact mul_nonpos_of_nonneg_of_nonpos
      (s_nonneg zero_small hb (hv.trans (by norm_num)))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (by norm_num))
  · exact mul_nonpos_of_nonpos_of_nonneg
      (s_nonpos zero_small hb (le_trans (by norm_num) hv))
      (div_nonneg (sub_nonneg.mpr hv) (by norm_num))

lemma timelike {z : V 4} (hlo : -0.1 ≤ x z) (hhi : x z ≤ 0.66) :
    bil (Model.g 0 z) (X z) (X z) < 0 := by
  have hx := lt_of_le_of_lt hhi (show (0.66:ℝ) < 2 by norm_num)
  rw [bil_g_zero, X_zero, fderiv_x_X hx, fderiv_ang_X hx, zero_dotProduct, add_zero,
    mul_one, mul_one, one_mul, ← two_mul, ← mul_assoc, mul_comm (s 0 _) 2,
    mul_assoc (b 0 _), ← sq]
  exact neg _ (le_trans (by norm_num) hlo) (hhi.trans (by norm_num))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread
