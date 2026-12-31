module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScopeTube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Tide

/-!
# Fences across profiles

Annulus backward containment for a full survey, across any
of the wings. For the outer test we derive a no-taper guarantee,
as well as absence of light except for rank 0 and the A chords.
See `Profile.{fenced_above,fenced_outer,fenced_belt,whole_outer,dark_outer}`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope

set_option autoImplicit false

public section

open ZoomCalc T.Glide Geo

variable [Request] [Design] [Forecast] [Zoom]
  {a : Ann K} {s : Slip} {b j : K}
  {i : Year.Cell} {w : Wing K}

local notation "d" => s.dial
local notation "p" => s.dialPrices

theorem outer_subset_belt (hw : Weather a s) :
    outer a d b ⊆ belt a d b 240 :=
  shady_subset (.refl _) (.of_le (mul_le_mul_of_nonneg_left
    (hw.diam_le .low) (by norm_num))) s.scale.Δ_pos.le le_rfl

namespace Profile

variable (h : Profile a s.dial i w)

include h

theorem dark_belt (hi : 3 ≤ i.rank.val) (non : i.rank ≠ 4)
    (hj : j ≤ 594) : Dark w (belt a d b j) :=
  fun _ hx lamp => hx.2 (((h.far hi non lamp).2 hx.1.2).mono s.scale.Δ_pos.le hj)

theorem dark_outer (hw : Weather a s) (hi : i.rank ≠ 0) (non : i.rank ≠ 4) :
    Dark w (outer a d b) := by
  rcases lt_or_ge i.rank.val 3 with small | large
  · obtain ⟨_, tide⟩ := h.short small
    apply tide.dark_outer
    rw [tier_row i (by omega)]
    have : i.rank.val ≠ 0 := fun hz => hi (Fin.ext hz)
    omega
  · exact (h.dark_belt large non (by norm_num)).sub (outer_subset_belt hw)

theorem fenced_above (_hw : Weather a s) (th : Threshold d b) : Fenced w (above a b) := by
  rcases lt_or_ge i.rank.val 3 with small | large
  · obtain ⟨_, tide⟩ := h.short small
    exact tide.fenced_above fun _ => th.lip
  by_cases four : i.rank = 4
  · exact (h.long four).fenced_above (by linarith only [s.scale.Hdiam_pos, th.cap])
  · intro _ y sw _
    exact Fuzzy.of_le (le_trans (by linarith only [s.scale.Hdiam_pos, th.cap])
      (h.far large four sw.lamp_start).1)

theorem fenced_outer (hw : Weather a s) (th : Threshold d b) : Fenced w (outer a d b) := by
  rcases lt_or_ge i.rank.val 3 with small | large
  · obtain ⟨_, tide⟩ := h.short small
    exact tide.fenced_outer hw fun _ => th.lip
  by_cases four : i.rank = 4
  · exact (h.long four).fenced_outer hw
  · exact (h.dark_outer hw (by intro e; rw [e] at large; contradiction) four).fenced

theorem fenced_belt (hw : Weather a s) (th : Threshold d b)
    (lo : 0 ≤ j) (hi : j ≤ 594) : Fenced w (belt a d b j) := by
  rcases lt_or_ge i.rank.val 3 with small | large
  · obtain ⟨_, tide⟩ := h.short small
    exact tide.fenced_shady hw (fun _ => th.lip)
      (by linarith only [hw.diam_le (row i), s.scale.Hdiam_pos])
  by_cases four : i.rank = 4
  · exact (h.long four).fenced_shady
      (by linarith only [s.scale.Hdiam_pos])
      (le_trans (by norm_num) lo)
      (hi.trans (by norm_num))
  · exact (h.dark_belt large four hi).fenced

theorem whole_outer (hw : Weather a s) (th : Threshold d b) : Whole w (outer a d b) := by
  rcases lt_or_ge i.rank.val 3 with small | large
  · obtain ⟨_, tide⟩ := h.short small
    exact tide.whole_outer th.pos.le
  by_cases four : i.rank = 4
  · exact (h.long four).whole_outer hw
  · exact (h.dark_outer hw (by intro e; rw [e] at large; contradiction) four).whole

end Profile

theorem Weather.room_belt (hw : Weather a s) {u : ℝ}
    (hu : 4 * (p).δ ≤ u) (hb : Low (u / 2) b) (lo : -3 * (d).Hdiam ≤ b) :
    Room u (belt a d b j) := by
  refine hw.room_shady (hw.door_fee.trans hu) hb ?_ lo (by linarith only [s.scale.Hdiam_pos])
  apply (Weather.door_low hu).of_abs_le
  rw [abs_of_pos (mul_pos (by norm_num) s.scale.Ldiam_pos)]
  exact le_trans (mul_le_mul_of_nonneg_left (hw.diam_le .low) (by norm_num)) (le_abs_self _)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope
