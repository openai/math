module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Office
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff -- internal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Label clamping in aperture charting

The label is useful across an inner interval, with axis data on a
larger range. Clamp smoothly everywhere; the extension ignores the axis
outside that outer range. Shared by comoving and compact builders. The
low-order cost is particularly mild: `clamp_drift`, one derivative for
free. No need for monotonicity or a specific profile off the useful interval.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clamp

set_option autoImplicit false

noncomputable section

open Ep (shutter)
open Gauge

-- begin internal

def bump : ContDiffBump (0 : ℝ) := ⟨7.4, 7.8, by norm_num, by norm_num⟩

def pin (y : ℝ) := bump y * y

lemma pin_smooth : ContDiff ℝ (⊤ : ℕ∞) pin :=
  bump.contDiff.mul contDiff_id

lemma pin_id (y : ℝ) (h : |y| ≤ 7.4) : pin y = y := by
  rw [pin, bump.one_of_mem_closedBall, one_mul]
  simpa [Metric.mem_closedBall, bump] using h

lemma pin_abs (y : ℝ) : |pin y| ≤ 7.8 := by
  rcases le_total |y| 7.8 with h | h
  · rw [pin, abs_mul, abs_of_nonneg bump.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans h
  · rw [pin, bump.zero_of_le_dist, zero_mul]
    · norm_num
    · simpa [bump] using h

lemma pin_sym (y : ℋ ℝ) : ordinary.Sym ⊤ pin y (fun _ => 1) 1 :=
  ordinary.sym_of_compactSupport
    (bump.hasCompactSupport.mul_right (f' := id)) pin_smooth y

lemma shutter_pos [Epoch] [Cur] : 0 < shutter := Real.rpow_pos_of_pos Ep.H.pos _

-- end internal

public section

/-- A smooth clamp at shutter scale. -/
def clamp [Epoch] [Cur] (y : ℝ) : ℝ := /-impl-/ shutter * pin (shutter⁻¹ * y)

variable [Epoch]

section
variable [Cur]

lemma clamp_cat (y : ℝ) : CAt ⊤ clamp y := /-impl-/
  contDiffAt_const.mul (pin_smooth.contDiffAt.comp _ (contDiffAt_const.mul contDiffAt_id))

lemma clamp_range (y : ℝ) : Front.range (clamp y) := /-impl-/ by
  unfold Front.range clamp
  rw [abs_mul, abs_of_pos shutter_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (pin_abs _) shutter_pos.le

lemma clamp_id {y : ℝ} (h : innerRange y) : clamp y = y := /-impl-/ by
  unfold innerRange at h
  rw [clamp, pin_id, mul_inv_cancel_left₀ shutter_pos.ne']
  rw [abs_mul, abs_of_pos (inv_pos.mpr shutter_pos), inv_mul_le_iff₀ shutter_pos, mul_comm]
  exact h

end

lemma clamp_sym (y : ℋ ℝ) :
    ordinary.Sym ⊤ clamp y (fun _ => shutter⁻¹) shutter := /-impl-/ by
  have L : ordinary.Fits ⊤ (fun y => shutter⁻¹ * y) y (fun _ => shutter⁻¹) (fun _ => 1) := by
    apply Fits.of_linear (shutter⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    intro _ _
    change ordinary.Dom (1 * (shutter⁻¹ * 1)) shutter⁻¹
    simp only [mul_one, one_mul]
    exact .refl
  simpa using! (Sym.const (Dom.refl (a := (shutter : ℋ ℝ)))).mul ((pin_sym _).comp L)

lemma clamp_drift (y : ℋ ℝ) :
    ordinary.Drift 1 clamp y (fun _ => 1) 1 := /-impl-/ by
  have h := (clamp_sym y).drift.lower (l := 1) le_top
  refine .build1 h.uc (fun i => (h.p1 le_rfl i).trans ?_)
  have e [Cur] : shutter * shutter⁻¹ = 1 := mul_inv_cancel₀ shutter_pos.ne'
  simp only [e, one_mul]
  exact .refl

lemma outer [Cur] {u : ℝ} (h : innerRange u) : range u := by
  rw [← clamp_id h]; exact clamp_range _

lemma inner_zero [Cur] : innerRange 0 := /-impl-/ by
  unfold innerRange; rw [abs_zero]
  exact mul_nonneg (by norm_num) shutter_pos.le

lemma zero_range : Ev (range 0) := .all (outer inner_zero)

lemma clamp_zero [Cur] : clamp 0 = 0 := clamp_id inner_zero

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clamp
