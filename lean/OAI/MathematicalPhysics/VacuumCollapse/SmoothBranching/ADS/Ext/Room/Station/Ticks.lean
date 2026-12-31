module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomStationDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Ticking through a session

Laws of the Station dial. Generic stepping and width bounds, and
how to find rungs of the dawn ladder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Forecast]

namespace Dial

variable (d : Dial)

/-- Basic sizing facts about an active dial. -/
structure Armed : Prop where
  first_lo : d.y.x / d.y.menu.v 240.5 ≤ d.first
  first_hi : d.first ≤ d.y.x * c 77.5
  start_lo : d.y.f * d.y.menu.v 234.3 ≤ d.start
  ordered : d.start ≤ d.goal
  goal_hi : d.goal ≤ d.y.f * d.y.menu.v 240.5

theorem dawn_armed (y : Year) : Armed (dawn y) where
  first_lo := by dsimp [dawn]; eprice [y.pos]
  first_hi := by dsimp [dawn]; eprice [y.pos]
  start_lo := le_rfl
  ordered := by dsimp [dawn]; eprice [y.pos]
  goal_hi := by dsimp [dawn]; eprice [y.pos]

open Calendar (slip) in
theorem renew_armed [Block] [Bell] [AlmanacTables] [Zoom]
    [Desk] [Desk.Compact] [Calendar] :
    Armed (renew (slip 0) (slip 1).year) where
  first_lo := by dsimp [renew]; split <;> eprice []
  first_hi := by dsimp [renew]; split <;> eprice []
  start_lo := by dsimp [renew]; eprice []
  ordered := by dsimp [renew]; eprice []
  goal_hi := by dsimp [renew]; eprice []

theorem N_pos : 0 < d.N := by eprice []

theorem fee_pos : 0 < d.fee := by eprice [d.y.pos]

theorem gain_pos : 0 < d.gain := by eprice [d.y.pos]

theorem progress_mono : StrictMono d.progress := by
  intro i j h
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (Nat.cast_pos.mpr d.N_pos)

theorem progress_zero : d.progress 0 = 0 := by simp [progress]

theorem progress_N : d.progress d.N = 1 :=
  div_self (Nat.cast_pos.mpr d.N_pos).ne'

theorem progress_nonneg (i : ℕ) : 0 ≤ d.progress i :=
  d.progress_zero ▸ d.progress_mono.monotone (Nat.zero_le _)

theorem progress_le_one {i : ℕ} (hi : i ≤ d.N) : d.progress i ≤ 1 :=
  (d.progress_mono.monotone hi).trans_eq d.progress_N

theorem width_mono : StrictMono d.width := by
  intro i j h
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) d.fee_pos) _

theorem width_zero : d.width 0 = d.first := by simp [width]

theorem first_le_width (i : ℕ) : d.first ≤ d.width i :=
  d.width_zero ▸ d.width_mono.monotone (Nat.zero_le _)

theorem width_succ (i : ℕ) : d.width (i+1) = d.width i + d.fee := by
  simp [width, add_mul, add_assoc]

theorem width_lt {i : ℕ} (hi : i ≤ d.N + 1) :
    d.width i < d.first + d.y.x / d.y.menu.v 242.9 := by
  apply (d.width_mono.monotone hi).trans_lt
  unfold width
  eprice [d.y.pos]

theorem ask_mono : Monotone d.ask := by
  intro i j h
  refine min_le_min ?_ le_rfl
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) d.gain_pos.le) _

theorem ask_le (i : ℕ) : d.ask i ≤ d.goal + 4*d.gain :=
  min_le_right ..

theorem ask_step (i : ℕ) : d.ask (i+1) ≤ d.ask i + d.gain := by
  rw [ask, ask, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, ← min_add_add_right]
  exact min_le_min le_rfl (le_add_of_nonneg_right d.gain_pos.le)

namespace Armed

variable {d} (hd : d.Armed)
include hd

theorem first_pos : 0 < d.first := by eprice [d.y.pos, hd.first_lo]

theorem width_pos (i : ℕ) : 0 < d.width i :=
  hd.first_pos.trans_le (d.first_le_width i)

theorem width_lt_twice {i : ℕ} (hi : i ≤ d.N + 1) :
    d.width i < 2 * d.first := by
  eprice [d.y.pos, hd.first_lo, d.width_lt hi]

theorem width_hi {i : ℕ} (hi : i ≤ d.N + 1) :
    d.width i < d.y.x * c 77.51 := by
  eprice [d.y.pos, hd.first_hi, hd.width_lt_twice hi]

theorem gain_covers {i : ℕ} (hi : i ≤ d.N + 1) :
    d.width i * c 200 < d.gain := by
  eprice [d.y.pos, hd.width_hi hi]

theorem start_pos : 0 < d.start := by eprice [d.y.pos, hd.start_lo]

theorem gain_start : 10^6 * d.gain < d.start := by eprice [d.y.pos, hd.start_lo]

theorem ask_zero : d.ask 0 = d.start := by
  unfold ask
  rw [Nat.cast_zero, zero_mul, add_zero]
  exact min_eq_left (hd.ordered.trans <| le_add_of_nonneg_right <| mul_nonneg
    (by norm_num) d.gain_pos.le)

theorem start_le_ask (i : ℕ) : d.start ≤ d.ask i :=
  hd.ask_zero ▸ d.ask_mono (Nat.zero_le _)

theorem ask_N : d.ask d.N = d.goal + 4*d.gain := by
  apply min_eq_right
  eprice [d.y.pos, hd.start_pos, hd.goal_hi]

end Armed

theorem stage_le_of {i : ℕ} {j : Year.Rank}
    (h : j = 9 ∨ d.ask i ≤ stop d.y j + 4*d.gain) :
    d.stage i ≤ j := by
  apply Finset.min'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

theorem stage_le (i : ℕ) : d.stage i ≤ 9 :=
  d.stage_le_of (.inl rfl)

theorem stage_bound (i : ℕ) :
    d.stage i = 9 ∨ d.ask i ≤ stop d.y (d.stage i) + 4*d.gain := by
  have hm : d.stage i ∈ Finset.univ.filter (fun j =>
      j = 9 ∨ d.ask i ≤ stop d.y j + 4 * d.gain) := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2

theorem stage_mono : Monotone d.stage := by
  intro i j h
  exact d.stage_le_of <| (d.stage_bound j).imp_right <| le_trans <| d.ask_mono h

end Dial

/-! ### Dawn ladder -/

variable (y : Year)

theorem stop_pos (j : Year.Rank) : 0 < stop y j := by eprice [y.pos]

theorem stop_gap {j k : Year.Rank} (h : j < k) :
    stop y j * 10^32 ≤ stop y k := by
  have : j.val < k.val := h
  eprice [y.pos, this]

theorem stop_summit (j : Year.Rank) : stop y j < summit y := by
  eprice [y.pos, j.isLt]

theorem stop_mono : StrictMono (stop y) := by
  intro j k h
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right (stop_pos y j) (by norm_num)) (stop_gap y h)

namespace Dial

theorem stage_le_iff (d : Dial) (i : ℕ) {j : Year.Rank} (hj : j < 9) :
    d.stage i ≤ j ↔ d.ask i ≤ stop d.y j + 4*d.gain := by
  refine ⟨fun h => ?_, fun h => d.stage_le_of (.inr h)⟩
  exact ((d.stage_bound i).resolve_left (h.trans_lt hj).ne).trans
    (add_le_add_left ((stop_mono d.y).monotone h) _)

theorem dawn_start_stop (j : Year.Rank) :
    (dawn y).start ≤ stop y j := by
  dsimp [dawn]; eprice [y.pos]

theorem dawn_stage_zero : (dawn y).stage 0 = 0 := by
  apply le_antisymm _ (Fin.zero_le _)
  apply stage_le_of
  right
  rw [(dawn_armed y).ask_zero]
  exact (dawn_start_stop y 0).trans (le_add_of_nonneg_right <| mul_nonneg
    (by norm_num) (gain_pos _).le)

theorem dawn_stage_N : (dawn y).stage (dawn y).N = 9 := by
  apply ((dawn y).stage_bound _).resolve_right
  rw [(dawn_armed y).ask_N]
  exact not_le.mpr <| add_lt_add_left (stop_summit y _) _

/-- Last ask at a given rung; thus every through-wall layer is bought
with margin in time. -/
theorem dawn_rung {j : Year.Rank} (hj : j < 9) :
    ∃ i < (dawn y).N, (dawn y).stage i = j ∧ j < (dawn y).stage (i+1) ∧
      stop y j + 3*(dawn y).gain < (dawn y).ask i := by
  let d := dawn y
  let i := Nat.findGreatest (fun i => d.stage i ≤ j) d.N
  have hs : d.stage i ≤ j := by
    apply Nat.findGreatest_spec (P := fun i => d.stage i ≤ j) (Nat.zero_le d.N)
    exact (dawn_stage_zero y).le.trans (Fin.zero_le _)
  have hi : i < d.N := lt_of_not_ge fun h => by
    have bad := ((d.stage_mono h).trans hs).trans_lt hj
    exact bad.ne (dawn_stage_N y)
  have he : ¬ d.stage (i+1) ≤ j := fun h =>
    Nat.not_succ_le_self i (Nat.le_findGreatest hi h)
  have hp : stop d.y j + 3*d.gain < d.ask i := by
    have := (not_le.mp (mt (d.stage_le_iff (i+1) hj).mpr he)).trans_le (d.ask_step i)
    linarith only [this]
  refine ⟨i, hi, hs.eq_of_not_lt ?_, not_le.mp he, hp⟩
  intro h
  have hs' := (d.stage_le_iff i (h.trans hj)).mp le_rfl
  have hd : d.Armed := dawn_armed y
  have hl : d.start ≤ stop d.y (d.stage i) := dawn_start_stop y _
  linarith only [hp, hs', stop_gap d.y h, hl, hd.gain_start, d.gain_pos]

theorem dawn_stage_step (i : ℕ) :
    ((dawn y).stage (i+1)).val ≤ ((dawn y).stage i).val + 1 := by
  let d := dawn y
  change (d.stage (i+1)).val ≤ (d.stage i).val + 1
  by_contra! h
  let j : Year.Rank := ⟨_, h.trans (d.stage (i+1)).isLt⟩
  have hj : j < d.stage (i+1) := h
  have hj' : d.stage i < j := Nat.lt_succ_self _
  obtain ⟨k, _, he, _⟩ := dawn_rung y (hj.trans_le (d.stage_le _))
  change d.stage k = j at he
  rcases le_or_gt k i with hk|hk
  · exact (he.ge.trans (d.stage_mono hk)).not_gt hj'
  · exact ((d.stage_mono hk).trans he.le).not_gt hj

end Dial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
