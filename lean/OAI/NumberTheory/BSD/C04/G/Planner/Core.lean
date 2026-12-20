module
public import OAI.NumberTheory.BSD.C04.G.Planner.Candidate
public import OAI.NumberTheory.BSD.C04.G.P.GridFacts

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b}
variable (r) (j : r.J) (bin : Fin r.n) (i : Fin b.D)

theorem room_for_planner : r.Room where
  k_ok := by money
  small a := (r.sum_mass_le a).trans (by money)
  count_ok _ := by money
  N_ok := r.N_pos

theorem course_stats (h : r.Moments j) : Course.Stats r j where
  mean_pos := h.mean_pos
  score_nonneg := r.score_nonneg j
  vol_nonneg m := (r.vol_pos m).le
  mean := r.sum_score j
  second := r.sum_score_sq j

namespace CoreGeometry

lemma stem_rect (l u h) : Stem (r.rect i l u h) := by
  intro x y hc ha hy
  rw [mem_rect] at hy ⊢
  rw [hc]
  exact ⟨hy.1, ((r.age i).hi_strictMono.monotone ha).trans hy.2⟩

lemma zone_initial : r.zone j i ⊆ r.initial j i := by
  refine r.rect_mono i ?_ ?_ le_rfl
  · unfold fullLo zoneLo; split <;> money
  · unfold fullHi zoneHi; split <;> money

lemma zone_band (g) : r.zone j 0 ⊆ r.band j bin g 0 := by
  refine r.rect_mono _ ?_ ?_ (by money)
  · simp only [bandLo, zoneLo, ↓reduceIte]
    rw [mul_comm r.eps, ← mul_neg]
    gcongr
    · exact (r.ell_pos ..).le
    · exact (r.offset_bounds ..).2
  · simp only [bandHi, zoneHi, ↓reduceIte]
    rw [mul_comm r.eps]
    exact mul_le_mul_of_nonneg_left (by money) (r.ell_pos ..).le

lemma nest (j' : r.J) (h : j i < j' i) :
    r.full j i ⊆ r.zone j' i := by
  have hh : r.H j i ≤ r.eps * r.H j' i := by money only [r.aperture_separation i h]
  refine r.rect_mono _ ?_ ?_ hh
  · unfold fullLo zoneLo
    split
    · subst i; exact neg_le_neg hh
    · exact le_rfl
  · unfold fullHi zoneHi
    split
    · subst i; exact hh
    · exact le_rfl

lemma zone_eligible : Eligible (r.zone j i) := by
  refine ⟨stem_rect r i _ _ _, ?_⟩
  by_cases h : i = 0
  · subst i
    simp only [weigh, zone, zoneLo, zoneHi, ↓reduceIte]
    rw [r.sum_mass_rect _ (r.col_spec.eps_neg j) (r.col_spec.eps_pos j)
      ((r.age_spec 0).eps j) (by money)]
    money
  · have he : r.zone j i = r.initial j i := by
      simp [zone, initial, zoneLo, zoneHi, fullLo, fullHi, h]
    rw [he, weigh, sum_mass_initial, ite_eq_right h]
    money

lemma full_eligible : Eligible (r.full j i) :=
  (zone_eligible r j i).of_subset (stem_rect r i _ _ _)
    ((zone_initial r j i).trans (r.initial_subset_full ..))

lemma cell_nonempty : Nonempty (r.Cell i) := by
  let j : r.J := fun _ ↦ 0
  have := r.room_for_planner
  have hp := (zone_eligible r j i).pos
  have hn : r.zone j i ≠ ∅ := by
    intro e
    rw [e, weigh_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨x,_⟩ := nonempty_iff_ne_empty.mpr hn
  exact ⟨x⟩

lemma col_unique {i : Fin b.D} (h : i ≠ 0) (x y : r.Cell i) : x.col = y.col := by
  have : Subsingleton (r.col i).Idx := by
    rw [col_unit _ h]
    exact inferInstanceAs (Subsingleton (Fin 1))
  exact Subsingleton.elim ..

/-! ### Central region -/

lemma core_band_col (g) :
    r.bandLo j bin g i ≤ r.coreLo j bin i ∧ r.coreHi j bin i ≤ r.bandHi j bin g i := by
  unfold bandLo coreLo coreHi bandHi offset
  split
  · exact ⟨mul_le_mul_of_nonneg_left (r.start_mono _ (r.grid_center_bounds _).2.le)
        (r.ell_pos ..).le,
      mul_le_mul_of_nonneg_left (by gcongr; exact r.start_mono _ (r.grid_center_bounds _).1.le)
        (r.ell_pos ..).le⟩
  · exact ⟨le_rfl,le_rfl⟩

lemma core_band (g) : r.core j bin i ⊆ r.band j bin g i := by
  obtain ⟨hl,hu⟩ := core_band_col r j bin i g
  exact sdiff_subset.trans (r.rect_mono i hl hu le_rfl)

lemma core_full : r.core j bin i ⊆ r.full j i :=
  (core_band r j bin i 0).trans (r.band_subset_full ..)

lemma core_age {c} (hc : c ∈ r.core j bin i) :
    r.eps * r.H j i < (r.age i).hi c.age := by
  rw [core, mem_sdiff, mem_rect, mem_rect] at hc
  exact not_le.mp fun h ↦ hc.2 ⟨hc.1.1,h⟩

lemma disjoint : Disjoint (r.initial j i) (r.core j bin i) :=
  disjoint_left.mpr fun _ hx hc ↦ not_le.mpr (core_age r j bin i hc) ((r.mem_rect _).mp hx).2

lemma stem_core : Stem (r.initial j i ∪ r.core j bin i) := by
  intro x y hc ha hy
  rw [mem_union] at hy ⊢
  rcases hy with hy|hy
  · exact .inl (stem_rect r i _ _ _ x y hc ha hy)
  by_cases hx : (r.age i).hi x.age ≤ r.eps * r.H j i
  · have hf := (r.mem_rect _).mp (core_full r j bin i hy)
    left
    rw [initial, mem_rect, hc]
    exact ⟨hf.1,hx⟩
  · right
    rw [core, mem_sdiff] at hy ⊢
    exact ⟨stem_rect r i _ _ _ x y hc ha hy.1, fun h ↦ hx ((r.mem_rect _).mp h).2⟩

/-- Reduction factor in central width. -/
def share : ℝ := if i = 0 then 1 - r.eps * (1 - 4*r.eps) else 1

lemma share_bounds :
    1 - r.eps ≤ share r i ∧ share r i ≤ 1 := by
  unfold share
  split <;> money

lemma core_width_zero :
    r.coreHi j bin 0 - r.coreLo j bin 0 = share r 0 * r.ell j := by
  simp only [share, coreHi, coreLo, ↓reduceIte]
  rw [← r.start_length bin]
  ring

lemma core_width :
    (r.coreHi j bin i - r.coreLo j bin i) / r.denom i =
      share r i * r.v j i / r.H j i := by
  cases i using Fin.cases with
  | zero =>
    rw [core_width_zero, v_zero, denom, ite_eq_left rfl]
    change _ = _ / r.ell j
    have := r.ell_pos j
    field_simp
  | succ i =>
    simp only [coreHi, coreLo, denom, share, ite_eq_right i.succ_ne_zero, v_succ, sub_zero]
    change _ = _ / r.ap j i
    have := r.ap_pos j i
    field_simp

lemma core_marks :
    (r.col i).mark (r.coreLo j bin i) ∧
    (r.col i).mark (r.coreHi j bin i) ∧
    r.coreLo j bin i ≤ r.coreHi j bin i := by
  obtain rfl|h := eq_or_ne i 0
  · have he : r.coreLo j bin 0 ≤ r.coreHi j bin 0 := by
      rw [← sub_nonneg, core_width_zero]
      money only [share_bounds r 0]
    refine ⟨?_,?_,he⟩
    · rw [coreLo, ite_eq_left rfl]
      exact r.col_spec.start_lo _ _ (.inr rfl)
    · rw [coreHi, ite_eq_left rfl]
      exact r.col_spec.start_hi _ _ (.inl rfl)
  · simpa only [coreLo, coreHi, fullLo, fullHi, ite_eq_right h] using And.intro
      (r.fullLo_mark j i) (And.intro (r.fullHi_mark j i) (r.fullLo_le_fullHi j i))

lemma mem_core {c} :
    c ∈ r.core j bin i ↔
      c.col ∈ (r.col i).cells (r.coreLo j bin i) (r.coreHi j bin i) ∧
      c.age ∈ (r.age i).cells (r.eps * r.H j i) (r.H j i) := by
  rw [(r.age i).mem_cells]
  constructor
  · intro hc
    have ha := core_age r j bin i hc
    rw [core, mem_sdiff, mem_rect] at hc
    exact ⟨hc.1.1,
      (((r.age_spec i).eps j).side c.age).resolve_right ha.not_ge, hc.1.2⟩
  · rintro ⟨h,hl,hu⟩
    rw [core, mem_sdiff, mem_rect, mem_rect]
    exact ⟨⟨h,hu⟩,fun hh ↦ not_le.mpr ((r.age i).lo_lt_hi _) (hh.2.trans hl)⟩

lemma sum_core (f : (r.age i).Idx → ℝ) :
    ∑ c ∈ r.core j bin i, f c.age * r.mass i c =
      (share r i * r.v j i / r.H j i) *
        ∑ t ∈ (r.age i).cells (r.eps * r.H j i) (r.H j i), f t * (r.age i).len t := by
  obtain ⟨hl,hu,he⟩ := core_marks r j bin i
  rw [← core_width r j bin i, ← (r.col i).sum_len_cells hl hu he,
    sum_div, sum_mul_sum, ← sum_product']
  refine sum_equiv (r.cellEquiv i)
    (by intro; rw [mem_product]; exact mem_core ..) ?_
  intro c _
  simp only [cellEquiv, mass, Equiv.coe_fn_mk]
  ring

lemma weigh_core :
    r.weigh i (r.core j bin i) =
      share r i * (1 - r.eps) * r.v j i := by
  have h := sum_core r j bin i (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [weigh, h, (r.age i).sum_len_cells ((r.age_spec i).eps j)
    ((r.age_spec i).H j) (by money)]
  have := r.H_pos j i
  field_simp

lemma weigh_core_bounds :
    (1 - 2 * r.eps) * r.v j i ≤ r.weigh i (r.core j bin i) ∧
    r.weigh i (r.core j bin i) ≤ r.v j i := by
  rw [weigh_core]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (r.v_pos ..).le,
    mul_le_of_le_one_left (r.v_pos ..).le ?_⟩
  all_goals money only [share_bounds r i]

lemma hub_volume :
    (1 - 2*b.D*r.eps) * r.vprod j ≤ ∑ m ∈ r.hub j bin, r.vol m := by
  calc
    _ ≤ (1 - 2*r.eps)^b.D * r.vprod j := by
      apply mul_le_mul_of_nonneg_right _ (r.vprod_pos ..).le
      rw [show 1 - 2*b.D*r.eps = 1 + b.D * (-(2*r.eps)) by ring, sub_eq_add_neg]
      exact one_add_mul_le_pow (by money) _
    _ = ∏ i, (1 - 2*r.eps) * r.v j i := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, vprod]
    _ ≤ _ := by
      rw [hub, sum_vol_pi]
      exact prod_le_prod₀ (by intros; money)
        (fun i _ ↦ (weigh_core_bounds r j bin i).1)

lemma hub_score :
    r.mean j - 2*b.D*r.eps*r.vprod j ≤ ∑ m ∈ r.hub j bin, r.raw j m * r.vol m := by
  have sub : r.hub j bin ⊆ Fintype.piFinset (r.band j bin 0) :=
    fun _ hx ↦ Fintype.mem_piFinset.mpr fun _ ↦
      core_band _ _ _ _ _ (Fintype.mem_piFinset.mp hx _)
  have h := sum_le_sum_of_subset_of_nonneg sub (f := fun m ↦ r.vol m - r.raw j m * r.vol m)
    (fun _ _ _ ↦ sub_nonneg.mpr
      (mul_le_of_le_one_left (r.vol_pos _).le (r.raw_le_one ..)))
  rw [sum_sub_distrib, sum_sub_distrib, sum_vol_band, sum_raw_band] at h
  linarith only [h, hub_volume r j bin]

/-! ### Probe information -/

private def cap (a H x : ℝ) : ℝ := max (a - x/H) 0

private lemma cap_nonneg (a H x) : 0 ≤ cap a H x := le_max_right ..

private lemma cap_anti (a) {H} (h : 0 < H) : Antitone (cap a H) := by
  intro x y hxy
  unfold cap
  gcongr

private lemma cap_step (a) {H x y} (h : 0 < H) (hxy : x ≤ y) :
    2 * (cap a H y * (y-x)) ≤ H * ((cap a H x)^2 - (cap a H y)^2) := by
  rcases le_total (a-y/H) 0 with hy|hy
  · rw [show cap a H y = 0 from max_eq_right hy]
    simp only [zero_mul, mul_zero, sq, sub_zero]
    have := cap_nonneg a H x
    positivity
  · have hx : 0 ≤ a-x/H := hy.trans (by gcongr)
    unfold cap
    rw [max_eq_left hx, max_eq_left hy]
    field_simp
    linarith only [sq_nonneg (x-y)]

private lemma cap_sum (a) {H} (h : 0 < H) (p : Partition)
    {l t} (hl : p.mark l) (hu : p.mark H) (hle : l ≤ H) (ht : t ≤ l) :
    2 * ∑ x ∈ p.cells l H, cap a H (p.hi x) * p.len x ≤ H * (cap a H t)^2 := by
  calc
    _ ≤ H * ∑ x ∈ p.cells l H,
          (-(cap a H (p.hi x))^2 - -(cap a H (p.lo x))^2) := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun x _ ↦ by
        rw [neg_sub_neg]
        exact cap_step a h (p.lo_lt_hi x).le

    _ ≤ _ := by
      rw [p.telescope_cells (fun x ↦ -(cap a H x)^2) hl hu hle]
      rw [neg_sub_neg]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans
        (pow_le_pow_left₀ (cap_nonneg ..) (cap_anti a h ht) _)) h.le

private lemma raw_cap (m : r.Cells) (c) :
    r.raw j (update m i c) =
      cap (r.room j i (fun a ↦ m a.val)) (r.H j i) ((r.age i).hi c.age) := by
  have he : update m i c = r.fill i (fun a ↦ m a.val) c := by
    funext a
    obtain rfl|h := eq_or_ne a i
    · rw [update_self, fill_self]
    · rw [update_of_ne h, fill_ne _ _ _ _ h]
  rw [he, raw_fill]
  rfl

lemma raw_anti (m : r.Cells) :
    Antitone (fun c ↦ r.raw j (update m i c)) := by
  intro c d h
  simp only [raw_cap]
  refine cap_anti _ (r.H_pos j i) ((r.age i).hi_strictMono.monotone ?_)
  exact (Cell.le_iff.mp h).elim (·.le) (fun ha ↦ ha.1.le)

lemma bright (m : r.Cells) (c) (hc : c ∈ r.initial j i) :
    (2 / r.v j i * ∑ d ∈ r.core j bin i, r.raw j (update m i d) * r.mass i d) ≤
      r.raw j (update m i c) ^ 2 := by
  let a := r.room j i (fun a ↦ m a.val)
  simp only [raw_cap]
  rw [sum_core r j bin i (fun x ↦ cap a (r.H j i) ((r.age i).hi x))]

  have hh := r.H_pos j i
  have hv := r.v_pos j i
  have hs : 0 ≤ share r i := by money only [share_bounds r i]
  have h := cap_sum a hh (r.age i) ((r.age_spec i).eps j)
    ((r.age_spec i).H j) (by money) ((r.mem_rect _).mp hc).2
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg _) (share_bounds r i).2)
  have h' := mul_le_mul_of_nonneg_left h (div_nonneg hs hh.le)
  exact le_trans (le_of_eq (by field_simp)) (le_trans h' (le_of_eq (by dsimp [a]; field_simp)))

end CoreGeometry
open CoreGeometry

theorem spark_for_planner : r.Spark where
  mass i c := (r.mass_pos i c).le
  cell := cell_nonempty r
  zone := zone_eligible r
  zone_initial := zone_initial r
  initial j i := stem_rect r i _ _ _
  initial_core := stem_core r
  disjoint := disjoint r
  subset j bin i := union_subset (r.initial_subset_full j i) (core_full r j bin i)
  full := full_eligible r
  nest j j' i := nest r j i j'
  weigh_core _ _ _ := (weigh_core_bounds ..).2
  weigh_initial j i := by rw [weigh, sum_mass_initial]; split <;> money
  weigh_full j i := by rw [weigh, sum_mass_full]; split <;> money
  raw _ _ := ⟨r.raw_nonneg .., r.raw_le_one ..⟩
  anti := raw_anti r
  score j bin g _ h := ite_eq_left (core_band r j bin 0 g (Fintype.mem_piFinset.mp h 0))
  total := hub_score r
  core_band j bin g := core_band r j bin 0 g
  zone_band := zone_band r
  bright := bright r
  col_unique := col_unique r

end OAI.NumberTheory.BSD.C04.G.Round
