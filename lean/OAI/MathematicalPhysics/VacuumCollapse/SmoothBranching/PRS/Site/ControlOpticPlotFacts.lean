module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPlot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Good

/-!
# Using Way geometry for coverage of Cartesian space

Proof of the diamond covering lemmas (`Site.Plotted`).
The active tiles are too small to meet the chamber overlap, or each other.
Each fits in a single period, since its packet has an assigned tick
(integer slot) and sits strictly between that tick and the next.

This allows us to use a closed strip in chamber time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site

set_option autoImplicit false

public section

open Cyl Set

variable {s : Site} {i : UnitID} {b : Bool} {x y z : V 4}

private theorem chart_unique {c : Bool} (hy : rad (sp y) < 0.10)
    (hz : rad (sp z) ≤ 0.14) (eq : putAt c y = putAt b z) : b = c ∧ y = z := by
  rcases show b = c ∨ b = (!c) from by cases b <;> cases c <;> decide with rfl | rfl
  · exact ⟨rfl, putAt_injective b eq⟩
  · have hm : putAt c y ∈ zone (!c) 0.14 := ⟨z, hz, eq.symm⟩
    rw [zone_other (by constructor <;> norm_num)] at hm
    exact False.elim ((hm.trans_lt hy).not_ge (by norm_num))

private theorem dy_image (b : Bool) {d : ℤ} {S S' : Set (V 4)}
    (h : ∀ y, y + tx (shift d) 0 ∈ S' ↔ y ∈ S) :
    dy d x ∈ putAt b '' S' ↔ x ∈ putAt b '' S := by
  constructor
  · rintro ⟨z, hz, eq⟩
    obtain ⟨y, rfl⟩ : ∃ y, y + tx (shift d) 0 = z := ⟨_, sub_add_cancel z _⟩
    rw [putAt_dy] at eq
    exact ⟨y, (h _).mp hz, by rw [← dy_neg_dy d (putAt b y), eq, dy_neg_dy]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (h y).mpr hy, putAt_dy ..⟩

/-- Home detected from the closed period strip. -/
theorem home_iff_mem {t : ℝ} (hi : s.has i) (ht : i.age t ∈ Ioo 0 (Real.log 2)) :
    s.home i ↔ t ∈ Icc 0 s.period := by
  have mono : StrictMono shift := fun _ _ h =>
    mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) (Real.log_pos (by norm_num))
  have a : shift i.slot < t := sub_pos.mp ht.1
  have b : t < shift (i.slot + 1) := by
    rw [shift_add, show shift 1 = Real.log 2 by simp [shift]]
    exact sub_lt_iff_lt_add'.mp ht.2
  constructor
  · rintro ⟨_, hl, hr⟩
    refine ⟨?_, b.le.trans (mono.monotone (Int.add_one_le_of_lt hr))⟩
    rw [← shift_zero]
    exact (mono.monotone hl).trans a.le
  · rintro ⟨hl, hr⟩
    rw [← shift_zero] at hl
    have hx := mono.lt_iff_lt.mp (hl.trans_lt b)
    exact ⟨hi, by omega, mono.lt_iff_lt.mp (a.trans_le hr)⟩

section
variable (g : s.way.Good)
include g

theorem home_tile (hi : s.has i) (hy : y ∈ s.way.tile i) :
    s.home i ↔ y 0 ∈ Icc 0 s.period :=
  have h := g.tile_slot hi hy
  home_iff_mem hi ⟨lt_trans (by norm_num) h.1, h.2.trans (sub_lt_self _ (by norm_num))⟩

theorem tile_put (hi : s.has i) (hx : putAt b y ∈ s.tile i)
    (hy : rad (sp y) ≤ 0.14) : b = i.origin ∧ y ∈ s.way.tile i := by
  obtain ⟨z, hz, eq⟩ := hx
  obtain ⟨hb, rfl⟩ := chart_unique (g.centered _ hi _ hz) hy eq
  exact ⟨hb, hz⟩

theorem tile_disjoint {j : UnitID} (hi : s.has i) (hj : s.has j)
    (hx : x ∈ s.tile i) (hx' : x ∈ s.tile j) : i = j := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hb, hy'⟩ := tile_put g hj hx' ((g.centered _ hi _ hy).le.trans (by norm_num))
  exact g.tile_unique hi hj hb hy hy'

theorem diamond_tile (hi : s.has i) {T} (ht : T ≤ Way.maxT) :
    s.diamond i T ⊆ s.tile i :=
  image_mono (g.diamond_tile hi ht)

theorem tile_zone (hi : s.has i) (hx : x ∈ s.tile i) :
    x ∈ zone b 0.12 ↔ b = i.origin := by
  constructor
  · rintro ⟨y, hy : rad (sp y) ≤ 0.12, rfl⟩
    exact (tile_put g hi hx (hy.trans (by norm_num))).1
  · rintro rfl
    obtain ⟨y, hy, rfl⟩ := hx
    exact putAt_mem_zone.mpr ((g.centered _ hi _ hy).le.trans (by norm_num))

/-- Diamond covering facts for the Cartesian punctured space. -/
theorem plotted : s.Plotted where
  ticks := g.ticks_two
  exterior_X := by
    rintro _ ⟨b, y, _, rfl⟩
    exact putAt_ne b y
  open_exterior := by
    rw [exterior, ofPred_exists]
    exact isOpen_iUnion fun b => isOpenMap_putAt b _ (g.exterior_open b)
  exterior_iff {b y} hy := by
    refine ⟨?_, fun h => ⟨b, y, h, rfl⟩⟩
    rintro ⟨c, z, hz, eq⟩
    refine ⟨hy, ?_⟩
    rintro i hi rfl hh
    have h : rad (sp z) < 0.138 := hz.1
    obtain ⟨rfl, rfl⟩ := chart_unique (g.centered _ hi _ (g.hole_tile hi hh))
      (h.le.trans (by norm_num)) eq.symm
    exact hz.2 i hi rfl hh
  dy_exterior {k _} :=
    exists_congr fun b => dy_image b (fun _ => (g.repeat_echo k).exterior)
  cover hx := by
    obtain ⟨b, y, hy : rad (sp y) ≤ 0.125, rfl⟩ := zone_cover hx
    by_cases h : ∃ i, s.has i ∧ b = i.origin ∧ y ∈ s.way.hole i
    · obtain ⟨i, hi, rfl, hh⟩ := h
      exact .inr ⟨i, hi, y, s.way.hole_diamond i hh, rfl⟩
    · have hf : rad (sp y) < 0.138 := hy.trans_lt (by norm_num)
      exact .inl ⟨b, y, ⟨hf, fun i hi he hh => h ⟨i, hi, he, hh⟩⟩, rfl⟩
  open_diamond hi ht := isOpenMap_putAt _ _ (g.diamond_open hi ht)
  diamond_unique hi hj hx hy :=
    tile_disjoint g hi hj (diamond_tile g hi le_rfl hx) (diamond_tile g hj le_rfl hy)
  dy_diamond {i _} hi _ {k _} :=
    dy_image i.origin ((g.repeat_echo k).diamond hi _)
  diamond_put hi ht hx hy := by
    obtain ⟨z, hz, eq⟩ := hx
    obtain ⟨hb, rfl⟩ := chart_unique (g.centered _ hi _ (g.diamond_tile hi ht hz)) hy eq
    exact ⟨hb, hz⟩
  diamond_zone hi ht hx :=
    tile_zone g hi (diamond_tile g hi ht hx)
  diamond_home {_ _} hi ht {_} hy :=
    home_tile g hi (g.diamond_tile hi ht hy)

/-! ## Local finiteness -/

open Filter
open scoped Topology

private theorem finite_slot (d : ℤ) : {i | s.has i ∧ i.slot = d}.Finite := by
  apply (g.finite.image (fun i => i.shift ((d / s.ticks : ℤ) * s.ticks))).subset
  rintro i ⟨hi, rfl⟩
  exact ⟨_, (plotted g).reduce_home hi, i.shift_reduce _⟩

omit g in
private theorem close_slot {t t' : ℝ} (h : i.age t' ∈ Ioo 0.11 (Real.log 2 - 0.11))
    (hc : t' ∈ Ioo (t - 0.11) (t + 0.11)) : i.slot = ⌊t / Real.log 2⌋ := by
  have hp := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  rcases hc with ⟨a, b⟩
  change t' - i.slot * Real.log 2 ∈ _ at h
  rw [eq_comm, Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp, add_mul, one_mul]
  exact ⟨by linarith only [b, h.1], by linarith only [a, h.2]⟩

/-- Near a Cartesian point there is at most one tile to check. -/
theorem near_tiles (hx : x ≠ 0) :
    ∀ᶠ z in 𝓝 x, ∀ i, s.has i → z ∈ s.tile i → x ∈ s.tile i := by
  obtain ⟨b, hz⟩ := zone_cover hx
  let t := getAt b x 0
  have ct : ContinuousAt (fun z => getAt b z 0) x :=
    (continuous_apply _).continuousAt.comp (contDiffAt_getAt (zone_port hz)).continuousAt
  have ht : Ioo (t - 0.11) (t + 0.11) ∈ 𝓝 t :=
    Ioo_mem_nhds (sub_lt_self _ (by norm_num)) (lt_add_of_pos_right _ (by norm_num))
  let d := ⌊t / Real.log 2⌋
  have h : ∀ᶠ z in 𝓝 x, ∀ i ∈ {i | s.has i ∧ i.slot = d}, z ∈ s.tile i → x ∈ s.tile i := by
    rw [eventually_all_finite (finite_slot g d)]
    rintro i ⟨hi, -⟩
    by_cases ht : x ∈ s.tile i
    · exact .of_forall fun _ _ => ht
    have hc : IsClosed (s.tile i) :=
      ((g.tile_compact hi).image (contDiff_putAt _).continuous).isClosed
    exact (hc.isOpen_compl.eventually_mem ht).mono fun _ hz hj => (hz hj).elim
  filter_upwards [ct ht, zone_nhds hz (s := 0.14) (by norm_num), h] with z hc hz h
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [Set.mem_preimage, getAt_putAt] at hc
  exact fun i hi hm => h i ⟨hi, close_slot (g.tile_slot hi (tile_put g hi hm hy).2) hc⟩ hm

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site
