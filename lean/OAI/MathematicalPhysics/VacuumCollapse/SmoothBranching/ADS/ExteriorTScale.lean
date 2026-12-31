module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# Torus scales

Geometry from ADS. Lengths here (as in the manuscript)
in compact units, i.e. the units in which the Kerr reference has mass 1.
We fix the central latitude to be zero and the central radius to
be exactly `3 + s/200` where `s=photonWidth`.

Use exponent slots 300 and 250 for `δ` and `δ'` times the exponent of `h`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

variable [Request] [Design] [Moment]

/-- `R₀` -/
def ridgeR : ℝ := 1 / 200

/-- `ε = 1 / sqrt(Fₒ) = r / D` -/
def ridgeRatio : ℝ := d ^ ((S 300 : ℝ) / 2)

/-- `τ = ℓ^(-1/3)` -/
def ringTau : ℝ := d ^ ((S 250 : ℝ) / 3)

/-- `s` -/
def photonWidth : ℝ := h / ridgeRatio

/-- `D` -/
def glideWidth : ℝ := h * ridgeRatio

/-- `r` -/
def ringWidth : ℝ := glideWidth * ridgeRatio

/-- Kerr reference spin `√3 * s / 2`. -/
def holeSpin : ℝ := √3 * photonWidth / 2

/-- Central radius. -/
def ridgeRad : ℝ := 3 + photonWidth * ridgeR

theorem ridgeRatio_pos : 0 < ridgeRatio := Real.rpow_pos_of_pos d_pos _

theorem ringTau_pos : 0 < ringTau := Real.rpow_pos_of_pos d_pos _

theorem photonWidth_pos : 0 < photonWidth := div_pos h_pos ridgeRatio_pos

theorem glideWidth_pos : 0 < glideWidth := mul_pos h_pos ridgeRatio_pos

theorem ringWidth_pos : 0 < ringWidth := mul_pos glideWidth_pos ridgeRatio_pos

theorem holeSpin_pos : 0 < holeSpin :=
  div_pos (mul_pos (Real.sqrt_pos_of_pos (by norm_num)) photonWidth_pos) zero_lt_two

theorem ringTau_lt_one : ringTau < 1 :=
  Real.rpow_lt_one d_pos.le d_lt_one (div_pos
    (Nat.cast_pos.mpr (S_pos (by decide))) (by norm_num))

theorem ridgeRatio_lt_ringTau : ridgeRatio < ringTau := by
  apply Real.rpow_lt_rpow_of_exponent_gt d_pos d_lt_one
  apply lt_of_le_of_lt (div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_two (by norm_num))
  exact div_lt_div_of_pos_right
    (Nat.cast_lt.mpr ((Slot.lt_step _).trans_le
      (S_step (by decide) (by decide) (by decide)))) zero_lt_two

theorem ridgeRatio_lt_one : ridgeRatio < 1 :=
  ridgeRatio_lt_ringTau.trans ringTau_lt_one

theorem photonWidth_mul_ridgeRatio : photonWidth * ridgeRatio = h :=
  div_mul_cancel₀ _ ridgeRatio_pos.ne'

theorem photonWidth_mul_glideWidth : photonWidth * glideWidth = h ^ 2 := by
  rw [glideWidth, mul_left_comm, photonWidth_mul_ridgeRatio, sq]

theorem ringWidth_lt_glideWidth : ringWidth < glideWidth :=
  mul_lt_of_lt_one_right glideWidth_pos ridgeRatio_lt_one

theorem glideWidth_lt_h : glideWidth < h :=
  mul_lt_of_lt_one_right h_pos ridgeRatio_lt_one

theorem h_lt_photonWidth : h < photonWidth :=
  (lt_div_iff₀ ridgeRatio_pos).mpr glideWidth_lt_h

theorem ridgeRatio_sq : ridgeRatio ^ 2 = d ^ (S 300 : ℝ) := by
  rw [sq, ridgeRatio, ← Real.rpow_add d_pos, add_halves]

theorem photonWidth_lt_ridgeRatio : photonWidth < ridgeRatio := by
  rw [photonWidth, div_lt_iff₀ ridgeRatio_pos, ← sq, ridgeRatio_sq]
  exact scale_lt (by decide) (by decide) (by decide)

theorem photonWidth_lt_one : photonWidth < 1 :=
  photonWidth_lt_ridgeRatio.trans ridgeRatio_lt_one

theorem holeSpin_lt_photonWidth : holeSpin < photonWidth := by
  rw [holeSpin, div_lt_iff₀ zero_lt_two, mul_comm _ (2 : ℝ)]
  apply mul_lt_mul_of_pos_right _ photonWidth_pos
  exact Real.sqrt_lt' zero_lt_two |>.mpr (by norm_num)

theorem abs_holeSpin_lt_one : |holeSpin| < 1 := by
  rw [abs_of_pos holeSpin_pos]
  exact holeSpin_lt_photonWidth.trans photonWidth_lt_one

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
