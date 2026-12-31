module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw

/-!
# Depth scale of a G band
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Concert

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo T.Glide

variable [Zoom] [Request] [Design] [Forecast] {m : Menu}

theorem fee_zero (p : Concert m) : (p.picture 0).fee = Depth.D0 p.x := by
  have ne : (m.ratio : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (one_pos.trans m.one_lt_ratio)).ne'
  change (p.x * (m.ratio : ℝ)) * Band.scale 0 = _
  rw [Band.scale_zero, Spice.start, Spice.sig, ← mul_assoc, mul_assoc p.x,
    mul_inv_cancel₀ ne, mul_one]

theorem diam_eq (p : Concert m) (a) : (p.picture a).diam = mon (2 * (p.picture a).fee) := by
  change mon (p.picture a).fee ^ 2 = _
  rw [two_mul, mon_add, sq]

theorem diam_zero (p : Concert m) : (p.picture 0).diam = p.d.W := by
  rw [diam_eq, fee_zero]; rfl

namespace Ready
variable {p : Concert m} (h : p.Ready)
include h

theorem fee_lower (a) : Depth.D0 p.x ≤ (p.picture a).fee := by
  rw [← fee_zero p]
  exact mul_le_mul_of_nonneg_left
    (Band.scale_strict.monotone (Fin.zero_le a)) h.f_pos.le

theorem fee_lt {a} (ha : a ≠ 0) : Depth.D0 p.x < (p.picture a).fee := by
  rw [← fee_zero p]
  exact mul_lt_mul_of_pos_left
    (Band.scale_strict (lt_of_le_of_ne (Fin.zero_le a) (Ne.symm ha))) h.f_pos

theorem fee_upper (a) : (p.picture a).fee < p.f * db m :=
  mul_lt_mul_of_pos_left (Band.scale_bounds a).2 h.f_pos

theorem diam_high {a} (ha : a ≠ 0) : High (Depth.W p.x) (p.picture a).diam := by
  rw [diam_eq]
  exact (ExactPrice.mon _).price.high (mul_lt_mul_of_pos_left (h.fee_lt ha) two_pos)

theorem diam_le (a) : (p.picture a).diam ≤ p.d.W := by
  rw [diam_eq]
  exact mon_strictAnti.antitone (mul_le_mul_of_nonneg_left (h.fee_lower a) two_pos.le)

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Concert
