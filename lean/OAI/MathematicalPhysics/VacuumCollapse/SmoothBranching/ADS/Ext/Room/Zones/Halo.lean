module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsLap

/-!
# Halo order

For score tests (`capped`), including conversion to the lap
vocabulary of the scallop arguments.

This allows use of the tactic `kshore` after importing
`D.Geo.Scallops.Shore`. For instance `kshore [h.lap, ...]` if
`h` is a `capped` inequality, with goal e.g. an inequality or
a goal rewritten with `capped.lap_iff`. The tactic treats even
strict real inequalities (including at decimal literals) as
asserting gap beyond lap 1.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open D.Geo (Lap LapEq AtLeast)

variable [Zoom] {x y : K} {a b : ℝ}

namespace capped

theorem lap_iff : capped x a ↔ Lap 1 x (K.real a) := by
  constructor
  · intro h r hr
    simpa only [map_add, abs_one, mul_one] using h (a+r) (lt_add_of_pos_right _ hr)
  · intro h r hr
    simpa only [map_sub, abs_one, mul_one, add_sub_cancel] using h (r-a) (sub_pos.mpr hr)

theorem lap (h : capped x a) : Lap 1 x (K.real a) := lap_iff.mp h

theorem of_le (h : x ≤ K.real a) : capped x a := lap_iff.mpr (.of_le h)

theorem strict (h : capped x a) (lt : a < b) : x < K.real b := by
  obtain ⟨c, hac, hcb⟩ := exists_between lt
  exact (h _ hac).trans_lt (K.real_strictMono hcb)

theorem real_iff : capped (K.real b) a ↔ b ≤ a :=
  ⟨fun h => le_of_not_gt (fun lt => (h.strict lt).false),
   fun h => of_le (K.real_strictMono.monotone h)⟩

theorem of_lap (h : capped x a) (d : Lap 1 y x) : capped y a :=
  lap_iff.mpr (d.trans h.lap)

theorem of_smaller (h : capped x a) (d : y ≤ x) : capped y a := h.of_lap (.of_le d)

theorem atLeast_iff : capped x a ↔ AtLeast (-x) (-a) := by
  rw [lap_iff, D.Geo.AtLeast.lap_iff, map_neg]
  exact ⟨(·.neg), fun h => by simpa only [neg_neg] using h.neg⟩

theorem high (h : capped x a) (d : High 0 (y - x)) : capped y a := by
  apply h.of_lap
  intro r hr
  have pos : 0 < K.real r := by simpa using K.real_strictMono hr
  rw [abs_one, mul_one, add_comm, ← sub_le_iff_le_add]
  have lt := d.abs_lt (ExactPrice.real hr.ne').low
  rw [abs_of_pos pos] at lt
  exact (le_abs_self _).trans lt.le

end capped

theorem capped_high_iff (d : High 0 (y - x)) :
    capped x a ↔ capped y a :=
  ⟨(·.high d), (·.high (by simpa only [neg_sub] using d.neg))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
