module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

/-!
# Cutoffs and window
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl

set_option autoImplicit false

open scoped Accelerate FastAdditive

public noncomputable section

open Filter MeasureTheory
open scoped Topology Real

lemma low_norm (x : ℝ) : |low x| ≤ 1 := by
  unfold low
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma low_one {x : ℝ} (h : x ≤ 1) : low x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma low_zero {x : ℝ} (h : 2 ≤ x) : low x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma low_smooth : ContDiff ℝ (⊤ : ℕ∞) low := by
  unfold low
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

variable {n : ℕ}

lemma lowBall_smooth : ContDiff ℝ (⊤ : ℕ∞) (lowBall (n := n)) :=
  low_smooth.comp (by fun_prop)

lemma lowBall_zero {x : X n} (hx : 2 ≤ ‖x‖) : lowBall x = 0 := by
  apply low_zero
  rw [← len_sq_dot]
  nlinarith only [hx.trans (norm_le_len x)]

lemma lowBall_support : HasCompactSupport (lowBall (n := n)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
    (fun _ hx ↦ mem_closedBall_zero_iff.mpr <|
      le_of_not_gt fun h ↦ hx (lowBall_zero h.le))

theorem lowBall_eq_one (d : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ x : X d, ‖x‖ ≤ r → lowBall x = 1 := by
  have hc : ContinuousAt (fun x : X d ↦ x ⬝ᵥ x) 0 := by fun_prop
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.eventually (gt_mem_nhds (show (0 : X d) ⬝ᵥ 0 < 1 by simp)))
  exact ⟨r, hr, fun x hx ↦ low_one (h (mem_closedBall_zero_iff.mpr hx)).le⟩

lemma lowBall_off {B : ℝ} (hB : 0 < B) {x : X n} (hx : x ∉ Metric.closedBall 0 (2 * B)) :
    lowBall (B⁻¹ • x) = 0 := by
  apply lowBall_zero
  rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hB, mul_comm]
  exact le_of_not_ge fun h ↦ hx (mem_closedBall_zero_iff.mpr h)

namespace Para

lemma window_smooth : ContDiff ℝ (⊤ : ℕ∞) window := lowBall_smooth.div_const _

lemma window_zero {x : X 2} (hx : 2 ≤ ‖x‖) : window x = 0 := by
  rw [window, lowBall_zero hx, zero_div]

lemma window_integral : ∫ x, window x = 1 := by
  have hc := (lowBall_smooth (n := 2)).continuous
  have hi := hc.integrable_of_hasCompactSupport lowBall_support (μ := volume)
  have hpos : 0 < ∫ x : X 2, lowBall x := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := 0) hc hi
    · exact fun _ ↦ Real.smoothTransition.nonneg _
    · rw [lowBall, low_one (by simp)]
      exact one_ne_zero
  unfold window
  rw [integral_div, div_self hpos.ne']

lemma window_integral_shift {Y : X 2} {R : ℝ} (hY : ‖Y‖ + 2 ≤ R) :
    (∫ a in Metric.closedBall 0 R, window (Y - a)) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_left_eq_self, window_integral]
  intro a ha
  have : R < ‖a‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr ha)
  apply window_zero
  linarith only [this, hY, norm_le_norm_sub_add a Y, norm_sub_rev Y a]

end Para

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl
