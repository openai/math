module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Clearing the horizon

Elementary tools for support restrictions in the cylinders (V E).
The horizon's height range gives a continuous proxy for the gap,
even through the axis; this yields uniform margins on compact sets
and the open/closed properties of the regions.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Filter Topology

theorem periodic_rad_add {L : ℝ} : Periodic rad L := /-impl-/
  rad_echo .inner L

theorem gap_periodic {H : Horizon} {L : ℝ} (hp : Periodic H L) :
    Periodic (gap H) L := /-impl-/
  fun x => congrArg₂ (· - ·) (periodic_rad_add x) (hp x)

namespace IsHorizon

variable {k : ℕ∞} {s : Side} {g : GField} {h : Horizon} (hh : IsHorizon k s g Set.univ h)

include hh

theorem height_pos_univ (x : X 4) : 0 < h x := /-impl-/
  lt_trans (by norm_num) (hh.range x trivial).1

theorem lt_half_univ (x : X 4) : h x < 0.5 := /-impl-/
  (hh.range x trivial).2.trans (by norm_num)

theorem rad_lt_of_gap {x : X 4} (hx : gap h x ≤ 0) : rad x < 1 := /-impl-/
  (sub_nonpos.mp hx).trans_lt ((hh.lt_half_univ x).trans (by norm_num))

theorem tube_of_gap {x : X 4} (hx : gap h x ≤ 0) : x ∈ tube 1 := /-impl-/
  (hh.rad_lt_of_gap hx).le

/-- A continuous proxy for the gap, even at radius zero. -/
theorem continuous_guard :
    Continuous fun x => max (-0.1) (gap h x) := /-impl-/ by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 < rad x
  · exact continuousAt_const.max
      (continuous_rad.continuousAt.sub (hh.reg x trivial hx).continuousAt)
  have he : rad x < 0.1 := lt_of_le_of_lt (le_of_not_gt hx) (by norm_num)
  refine (continuousAt_const (y := -0.1)).congr ?_
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds he)] with y hy
  change rad y < _ at hy
  have hg : gap h y ≤ -0.1 :=
    (sub_le_sub hy.le (hh.range y trivial).1.le).trans (by norm_num)
  exact (max_eq_left hg).symm

theorem margin {K : Set (X 4)} (hc : IsCompact K) (hs : ∀ x ∈ K, gap h x < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, gap h x ≤ -δ := /-impl-/ by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, by simp⟩
  obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn hne hh.continuous_guard.continuousOn
  exact ⟨_, neg_pos.mpr (max_lt (by norm_num : (-0.1 : ℝ) < 0) (hs y hy)),
    fun x hx => by rw [neg_neg]; exact (le_max_right ..).trans (hm hx)⟩

theorem open_gap_neg : IsOpen {x | gap h x < 0} := /-impl-/ by
  have hopen := isOpen_lt hh.continuous_guard (continuous_const (y := 0))
  simpa [max_lt_iff, show (-0.1 : ℝ) < 0 by norm_num] using hopen

theorem closed_gap_nonpos : IsClosed {x | gap h x ≤ 0} := /-impl-/ by
  have hc := isClosed_le hh.continuous_guard (continuous_const (y := 0))
  simpa [show (-0.1 : ℝ) ≤ 0 by norm_num] using hc

theorem open_gap_pos : IsOpen {x | 0 < gap h x} := /-impl-/ by
  simpa [compl_ofPred] using hh.closed_gap_nonpos.isOpen_compl

end IsHorizon

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
