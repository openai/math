module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticDeck

/-!
# Reserves and geometry

Elementary containments and patch compatibility under inheritance.
The reserve at an unpinned vertex uses a larger region than in an
interpolation: it protects tiles even for packets to be added later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

public section

open Cyl Ultra Set

private theorem shift_mono : Monotone shift := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) (Real.log_nonneg (by norm_num))

/-- Interior slot times are safe for any period. -/
theorem UnitID.tube {i : UnitID} {p : ℕ} (hp : 0 < p)
    {y : V 4} (h : i.age (y 0) ∈ Icc 0.01 (Real.log 2 - 0.01))
    {δ : ℝ} (hy : rad (sp y) ≤ δ) :
    putAt i.origin y ∈ House.tube p δ := by
  refine ⟨i.origin, y, i.epoch p, rfl, hy, ?_⟩
  let z := (i.reduce p).slot
  have hs : z + i.epoch p * p = i.slot :=
    congrArg (fun i : UnitID => i.slot) (i.shift_reduce p)
  have key : Cyl.shift z + i.epoch p * Cyl.shift p = Cyl.shift i.slot := by
    rw [← shift_mul, ← Cyl.shift_add, hs]
  have h0 : 0 ≤ Cyl.shift z := Cyl.shift_zero ▸ shift_mono (i.reduce_home hp).1
  have h1 : Cyl.shift z + Real.log 2 ≤ Cyl.shift p := by
    simpa only [Cyl.shift_add, show Cyl.shift 1 = Real.log 2 by simp [Cyl.shift]]
      using (shift_mono (Int.add_one_le_iff.mpr (i.reduce_home hp).2))
  rw [UnitID.age, mem_Icc] at h
  constructor <;> linarith only [key, h, h0, h1]

theorem Way.Centered.tile_tube {W : Way} {δ : ℝ} (hc : W.Centered δ) (hg : W.Good)
    {p : ℕ} (hp : 2 ≤ p) (i : UnitID) (hi : W.has i) :
    putAt i.origin '' W.tile i ⊆ House.tube p δ := by
  rintro _ ⟨y, hy, rfl⟩
  apply i.tube (lt_of_lt_of_le (by decide) hp) _ (hc _ hi _ hy).le
  have ⟨ha, hb⟩ := hg.tile_slot hi hy
  exact ⟨le_trans (by norm_num) ha.le, hb.le.trans (sub_le_sub_left (by norm_num) _)⟩

/-- To cover a reserve, cover all tiles, and also cover
the tube if the station is not split. -/
theorem Settle.covers_reserve {s : Settle} (g : s.site.way.Good)
    {X : Set (V 4)}
    (ht : ∀ i, s.site.has i → putAt i.origin '' s.site.way.tile i ⊆ X)
    (hd : ¬ s.site.split → House.tube s.site.ticks s.box.δ ⊆ X) (pin : Prop) :
    s.reserve pin ⊆ X := by
  unfold Settle.reserve
  split
  · rintro _ ⟨i, hi, y, hy, rfl⟩
    exact ht i hi ⟨y, g.diamond_tile hi (by norm_num [Way.maxT, Way.L]) hy, rfl⟩
  · rename_i h
    exact hd (fun he => h (.inr he))

namespace Theater

variable {w v : Theater} {b : Bool}

namespace Online

variable (hw : w.Online)
include hw

theorem tile_tube :
    Ev (∀ i, w.site.has i → putAt i.origin '' w.site.way.tile i ⊆
      House.tube w.site.ticks w.box.δ) := by
  filter_upwards [hw.clear, hw.climate.rig.good, hw.climate.regular]
    with _ hc hg hr using hc.tile_tube hg hr.ticks

theorem reserve_tube :
    Ev (∀ pin, w.settle.reserve pin ⊆ House.tube w.site.ticks w.box.δ) := by
  filter_upwards [hw.climate.rig.good, hw.tile_tube]
    with _ hg ht using Settle.covers_reserve hg ht (fun _ => Subset.rfl)

theorem diamond_reserve :
    Ev (∀ i, w.site.has i → ∀ pin,
      putAt i.origin '' w.site.way.diamond i (15 * Way.L) ⊆ w.settle.reserve pin) := by
  filter_upwards [hw.climate.rig.good, hw.tile_tube] with _ hg ht
  intro i hi pin
  unfold Settle.reserve
  split
  · exact fun _ hx => ⟨i, hi, hx⟩
  · exact (image_mono (hg.diamond_tile hi (by norm_num [Way.maxT, Way.L]))).trans (ht i hi)

theorem sensor' :
    Ev (∀ b y, rad (sp y) ∈ Ico w.box.δ 0.138 → y ∈ w.site.way.exterior b) := by
  filter_upwards [hw.climate.rig.good, hw.clear] with _ hg hc
  exact fun _ y hy => ⟨hy.2, fun i hi _ hy' => (hc i hi y (hg.hole_tile hi hy')).not_ge hy.1⟩

theorem sensor :
    Ev (∀ b y, rad (sp y) ∈ Icc (1.5 * w.box.δ) 0.134 → putAt b y ∈ w.site.exterior) := by
  filter_upwards [hw.sensor', hw.cert.playing] with _ hs hp
  intro b y hy
  refine ⟨b, y, hs b y ⟨?_, hy.2.trans_lt (by norm_num)⟩, rfl⟩
  exact (le_mul_of_one_le_left hp.pos.le (by norm_num)).trans hy.1

theorem covers :
    Ev (∀ i, w.site.has i → w.site.way.Covers i (8 * w.site.H i)) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => hw.climate.rig.covers hi ?_
  have ha := hw.climate.toFair.H_huge hi
  refine ha.mono ?_
  filter_upwards [ha.pos] with _ hp using le_mul_of_one_le_left hp.le (by norm_num)

end Online

namespace Inherits

variable (h : w.Inherits v b) (hw : w.Online) (hv : v.Online)
include h hw hv

theorem tile_reserve :
    Ev (∀ i, w.site.has i → putAt i.origin '' w.site.way.tile i ⊆ v.settle.reserve False) := by
  filter_upwards [h.solo, h.safe, hw.climate.rig.good, hv.climate.regular] with _ hs hc hg hr
  have hn : ¬ (False ∨ v.settle.site.split) := not_or.mpr ⟨not_false, hs.not_split⟩
  rw [Settle.reserve, ite_eq_right hn]
  exact hc.tile_tube hg hr.ticks

theorem reserve : Ev (∀ pin, w.settle.reserve pin ⊆ v.settle.reserve False) := by
  filter_upwards [hw.climate.rig.good, h.tile_reserve hw hv, h.split] with _ hg ht hs
  exact Settle.covers_reserve hg ht (fun he => (he hs).elim)

variable [Way.API]

theorem patches :
    Ev (∀ i, v.site.has i →
      w.site.way.Patch v.site.way i (8 * w.site.H i) ∧
      v.site.way.Patch w.site.way i (8 * w.site.H i)) := by
  filter_upwards [hw.climate.rig.good, hv.climate.rig.good, h.inheritRows, hw.covers]
    with _ hg hg' hr hc
  intro i hi
  have hs := hr.stitch i hi
  exact Way.API.patches hs hg hg' (hc i hs.has)

theorem way_exterior : Ev (∀ c, w.site.way.exterior c ⊆ v.site.way.exterior c) := by
  filter_upwards [h.patches hw hv] with _ hp
  intro _ _ hx
  refine ⟨hx.1, fun i hi ho => ?_⟩
  rw [← (hp i hi).1.hole]
  exact hx.2 i (hp i hi).1.has ho

theorem exterior : Ev (w.site.exterior ⊆ v.site.exterior) := by
  filter_upwards [h.way_exterior hw hv] with _ he
  rintro x ⟨c, hx⟩
  exact ⟨c, image_mono (he c) hx⟩

end Inherits
end Theater

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
