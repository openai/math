module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Scalar


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder
open Analysis.AsymptoticField TwoRegionControl Program
open scoped FastCol

variable [Scale]

abbrev tEnd : 𝓡 := 0.37

class Signal where
  launch : 𝓡
  before : Wave 2
  after : Wave 2
  dip : 𝓡 → 𝓡
  shutter : 𝓡 → 𝓡

abbrev Signal.total [Signal] : Wave 2 := Signal.before + Signal.after

@[simp] theorem norm_end_sub : ‖tEnd - tReset‖ = 1 := by
  rw [show tEnd - tReset = 7/100 by norm_num [tEnd, tReset]]
  tfast

variable [p : Params]

abbrev gap := (power 210)⁻¹

class SignalOK [Signal] : Prop where
  launch_lo : tReset - (power 215)⁻¹ ≤ Signal.launch
  launch_hi : Signal.launch ≤ tReset - (power 213)⁻¹
  head : Active (Signal.launch + (power 212)⁻¹) (tReset - (power 212)⁻¹) Signal.before (e 211)
  tail : Active (tReset + (power 212)⁻¹) (tEnd - (power 212)⁻¹) Signal.after (e 211)
  dip_bound (t) : Signal.dip t ∈ Set.Icc 0 1
  dip_regular : Regular Signal.dip
  dip_jet (t) : JetBound (Metric.closedBall 0 (e 211)⁻¹) Signal.dip t 1
  dip_supp {t} : Signal.dip t ≠ 0 → t ∈ Set.Ioo (tReset + gap) (tEnd - gap)
  shutter_bound (t) : Signal.shutter t ∈ Set.Icc 0 1
  shutter_regular : Regular Signal.shutter
  shutter_jet (t) : JetBound (Metric.closedBall 0 (e 211)⁻¹) Signal.shutter t 1
  shutter_mono : Monotone Signal.shutter
  shutter_zero {t} : t ≤ Signal.launch + gap → Signal.shutter t = 0
  shutter_one {t} : Signal.launch + (power 212)⁻¹ ≤ t → Signal.shutter t = 1

theorem gap_pos : 0 < gap := inv_pos.mpr (cpowN_pos _)

theorem norm_gap : ‖gap‖ = (e 210)⁻¹ := by
  rw [gap, power, norm_inv, norm_cpowN]

theorem gap_lt_pad [FarApart] : gap < (power 212)⁻¹ := by tfast

private theorem padded : 0 < (power 212)⁻¹ := inv_pos.mpr (cpowN_pos _)

theorem back_end : tBack < tEnd := watch.back_lt.trans (by norm_num [tEnd])

theorem back_lt [FarApart] : tBack < tReset + gap := by
  rw [← sub_lt_iff_lt_add', back_sub_reset]
  tfast

namespace SignalOK
variable [Signal] [SignalOK]

theorem lt_launch : 0.29 < Signal.launch := by
  refine lt_of_lt_of_le ?_ SignalOK.launch_lo
  rw [lt_sub_comm, show tReset - 0.29 = 1/100 by norm_num [tReset]]
  refine col_lt (by norm_num) ?_
  rw [power, norm_inv, norm_cpowN, norm_div, norm_one, norm_ofNat_col, div_one]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (p.S_pos _))

theorem total_zero {t} (ht : t ≤ Signal.launch) : Signal.total t = 0 := by
  have h : t ≤ tReset := ht.trans (launch_hi.trans (sub_le_self _
    (inv_pos.mpr (cpowN_pos _)).le))
  rw [Signal.total, Pi.add_apply, head.before (ht.trans (le_add_of_nonneg_right padded.le)),
    tail.before (h.trans (le_add_of_nonneg_right padded.le)), add_zero]

theorem total_eq_after {t} (ht : tReset ≤ t) : Signal.total t = Signal.after t := by
  rw [Signal.total, Pi.add_apply, head.after ((sub_le_self _ padded.le).trans ht), zero_add]

variable [FarApart]

theorem head_room : Signal.launch + (power 212)⁻¹ < tReset - (power 212)⁻¹ := by
  rw [lt_sub_iff_add_lt, add_assoc, ← two_mul]
  exact (add_lt_add_of_le_of_lt launch_hi (by tfast)).trans_eq (sub_add_cancel ..)

theorem launch_lt : Signal.launch < tReset - gap :=
  (lt_add_of_pos_right _ padded).trans (head_room.trans (sub_lt_sub_left gap_lt_pad _))

theorem before : Active Signal.launch (tReset - gap) Signal.before (e 211) :=
  head.widen (le_add_of_nonneg_right padded.le) (sub_le_sub_left gap_lt_pad.le _)

theorem after : Active (tReset + gap) tEnd Signal.after (e 211) :=
  tail.widen (add_le_add_right gap_lt_pad.le _) (sub_le_self _ padded.le)

theorem rest_launch {t} (ht : t ≤ Signal.launch + gap) : Signal.before t = 0 :=
  head.before (ht.trans (add_le_add_right gap_lt_pad.le _))

theorem total_eq_before {t} (ht : t ≤ tBack) : Signal.total t = Signal.before t := by
  rw [Signal.total, Pi.add_apply, after.before (ht.trans back_lt.le), add_zero]

end SignalOK
end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
