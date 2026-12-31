module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate

/-!
# Optical time and frequency scales

For the early passage analysis of ADS §§X, Y.
This file specifies the margins used in the leading-wave optics;
it also fixes source frequency ranges here to facilitate the
transport along rays.

`Day` uses **line time**, not the time-circle representative.
The unit interval of negative times in it is just for padding;
we'll chiefly use `Day` from the launch slab onward.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false

@[expose] public section

noncomputable section

open Years
open scoped ContDiff

variable [Request] [Design]

/-- Cost exponent for optics; small compared with all incidence apertures. -/
def tau : ℝ := 1 / (c 180.5 : ℝ)

theorem tau_pos : 0 < tau :=
  one_div_pos.mpr (Nat.cast_pos.mpr (c_pos (by norm_num [Slot.Coarse, Slot.Valid])))

variable [Moment]

/-- Buffer around the central rays: loss factor (small power of N). -/
def nu : ℝ := N ^ tau

/-- Tube thickness in launch spatial coordinates. -/
def rho : ℝ := nu⁻¹

/-- Vertex offset. -/
def A : ℝ := m * N

/-- Early time window used for optics. -/
def Day [Tempo] (t : ℝ) : Prop :=
  -1 ≤ t ∧ sigma * t ≤ 4 * chi * Real.log N

theorem nu_pos : 0 < nu := Real.rpow_pos_of_pos N_pos _
theorem rho_pos : 0 < rho := inv_pos.mpr nu_pos
theorem A_pos : 0 < A := mul_pos m_pos N_pos

/-! ### Frequency bands at emission

The hard and medium parts overlap; we use support with margin,
not a sharp spectral edge.
-/

/-- Lower edge of source frequency. -/
def weLow (hard : Bool) : ℝ :=
  if hard then 0.5 * m⁻¹ * N ^ (-0.12 : ℝ) else N ^ (zed / 100)

/-- Upper edge of source frequency. -/
def weHigh (hard : Bool) : ℝ :=
  if hard then m⁻¹ * N ^ (b / 10) else 2 * m⁻¹ * N ^ (-0.12 : ℝ)

/-- Band selector with buffers around the emitted source bands. -/
def band (hard : Bool) (k : ℝ) : ℝ :=
  Ramp.step (32 * (k / weLow hard) - 1) *
  Ramp.step (2 - k / weHigh hard / 16)

theorem weLow_pos (hard : Bool) : 0 < weLow hard := by
  unfold weLow
  split
  · exact mul_pos (mul_pos (by norm_num) (inv_pos.mpr m_pos)) (Real.rpow_pos_of_pos N_pos _)
  · exact Real.rpow_pos_of_pos N_pos _

theorem weHigh_pos (hard : Bool) : 0 < weHigh hard := by
  unfold weHigh
  split
  · exact mul_pos (inv_pos.mpr m_pos) (Real.rpow_pos_of_pos N_pos _)
  · exact mul_pos (mul_pos zero_lt_two (inv_pos.mpr m_pos)) (Real.rpow_pos_of_pos N_pos _)

theorem band_nonneg (hard : Bool) (k : ℝ) : 0 ≤ band hard k :=
  mul_nonneg (Ramp.step_nonneg _) (Ramp.step_nonneg _)

theorem band_le_one (hard : Bool) (k : ℝ) : band hard k ≤ 1 :=
  (mul_le_of_le_one_left (Ramp.step_nonneg _) (Ramp.step_le_one _)).trans (Ramp.step_le_one _)

variable {hard : Bool} {k : ℝ}

theorem band_one (h₁ : weLow hard / 16 ≤ k) (h₂ : k ≤ 16 * weHigh hard) :
    band hard k = 1 := by
  have hl : 1 / 16 ≤ k / weLow hard :=
    (le_div_iff₀ (weLow_pos _)).mpr (by linarith only [h₁])
  have hu := (div_le_iff₀ (weHigh_pos _)).mpr h₂
  unfold band
  rw [Ramp.step_one (by linarith only [hl]), Ramp.step_one (by linarith only [hu]), one_mul]

theorem band_support (h : band hard k ≠ 0) :
    weLow hard / 32 < k ∧ k < 32 * weHigh hard := by
  constructor
  · by_contra! h'
    have hl : k / weLow hard ≤ 1 / 32 :=
      (div_le_iff₀ (weLow_pos _)).mpr (by linarith only [h'])
    exact h (mul_eq_zero_of_left (Ramp.step_zero (by linarith only [hl])) _)
  · by_contra! h'
    have hu := (le_div_iff₀ (weHigh_pos _)).mpr h'
    exact h (mul_eq_zero_of_right _ (Ramp.step_zero (by linarith only [hu])))

theorem band_contDiff (hard : Bool) : ContDiff ℝ ∞ (band hard) :=
  (Ramp.step_smooth.comp ((contDiff_const.mul
    (contDiff_id.div_const _)).sub contDiff_const)).mul <|
  Ramp.step_smooth.comp (contDiff_const.sub ((contDiff_id.div_const _).div_const _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
