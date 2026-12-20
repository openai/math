module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Measure
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Rack
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Order.UpperLower

/-!
# Counting axis midpoints in jet slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set MeasureTheory Filter Topology

/-! ## Counting by cells -/

namespace Midpoint

def interval (a : ℝ) {n : ℕ} (j : Fin n) : Set ℝ :=
  Ioc (a * (j.val : ℝ) / n) (a * (j.val + 1 : ℝ) / n)

lemma disjoint_interval {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (interval a (n := n))) := by
  intro i j h
  dsimp [Function.onFun]
  wlog hlt : i < j generalizing i j
  · exact (this h.symm (lt_of_le_of_ne (le_of_not_gt hlt) h.symm)).symm
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hlt)
  exact Ioc_disjoint_Ioc_of_le (by gcongr)

lemma interval_measure {a : ℝ} (ha : 0 < a) {n : ℕ} (j : Fin n) :
    (Age.uniform a).real (interval a j) = (n : ℝ)⁻¹ := by
  have hn := j.pos
  have hs : interval a j ⊆ Ioc 0 a := by
    refine Ioc_subset_Ioc (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact_mod_cast j.isLt
  unfold interval at hs ⊢
  rw [Measure.real, Age.uniform, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hs, Real.volume_Ioc,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  convert ENNReal.toReal_ofReal (r := (n : ℝ)⁻¹) (by positivity) using 3
  field_simp; ring

lemma dist_mid {a x : ℝ} (ha : 0 < a) {n : ℕ} (j : Fin n) (hx : x ∈ interval a j) :
    dist (Slot.mid a j) x ≤ a / n := by
  obtain ⟨hl, hr⟩ := hx
  have h : 0 ≤ a / n := by positivity
  rw [Slot.mid, Real.dist_eq, abs_le]
  ring_nf at *
  constructor <;> linarith

variable {ι : Type*}

abbrev Grid (d : ι → ℕ) := (i : ι) → Fin (d i)

def mid (a : ι → ℝ) {d : ι → ℕ} (j : Grid d) (i : ι) : ℝ :=
  Slot.mid (a i) (j i)

def cell (a : ι → ℝ) {d : ι → ℕ} (j : Grid d) : Set (ι → ℝ) :=
  univ.pi fun i => interval (a i) (j i)

def region (a : ι → ℝ) (d : ι → ℕ) (U : Set (ι → ℝ)) : Set (ι → ℝ) :=
  ⋃ j : {j : Grid d // mid a j ∈ U}, cell a j.1

variable {a : ι → ℝ} {d : ι → ℕ}

lemma disjoint_cell (ha : ∀ i, 0 < a i) {j k : Grid d} (h : j ≠ k) :
    Disjoint (cell a j) (cell a k) := by
  refine disjoint_left.2 fun x hx hx' => h (funext fun i => ?_)
  exact by_contradiction fun hne =>
    disjoint_left.mp (disjoint_interval (ha i) _ hne) (hx i trivial) (hx' i trivial)

variable [Fintype ι]

lemma measurable_cell (a : ι → ℝ) (j : Grid d) : MeasurableSet (cell a j) :=
  MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioc

lemma measurable_region (a : ι → ℝ) (d : ι → ℕ) (U : Set (ι → ℝ)) :
    MeasurableSet (region a d U) :=
  .iUnion fun _ => measurable_cell _ _

lemma cell_measure (ha : ∀ i, 0 < a i) (j : Grid d) :
    (axes a).real (cell a j) = (∏ i, (d i : ℝ))⁻¹ := by
  rw [Measure.real, cell, Measure.pi_pi, ENNReal.toReal_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => interval_measure (ha i) _

lemma region_measure (ha : ∀ i, 0 < a i) (d : ι → ℕ) (U : Set (ι → ℝ)) :
    (axes a).real (region a d U) =
      (Nat.card {j : Grid d // mid a j ∈ U} : ℝ) / ∏ i, (d i : ℝ) := by
  classical
  rw [region, measureReal_iUnion_fintype _ (fun _ => measurable_cell _ _)]
  · simp [cell_measure ha, div_eq_mul_inv, Nat.card_eq_fintype_card]
  · exact fun _ _ h => disjoint_cell ha (fun e => h (Subtype.ext e))

lemma ae_cover (ha : ∀ i, 0 < a i) :
    ∀ᵐ x ∂axes a, ∀ d : ι → ℕ, (∀ i, 0 < d i) → x ∈ region a d univ := by
  classical
  refine ae_all_iff.mpr fun d => ae_all_iff.mpr fun hd => ?_
  have hpos : 0 < ∏ i, (d i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hd i)
  rw [show (∀ᵐ x ∂axes a, x ∈ region a d univ) = (region a d univ ∈ ae (axes a)) from rfl,
    mem_ae_iff, ← measureReal_eq_zero_iff, measureReal_compl (measurable_region ..),
    region_measure ha, Measure.real, axes_univ ha]
  simp [Grid, Nat.card_eq_fintype_card, Fintype.card_pi, hpos.ne']

lemma ae_stable (a : ι → ℝ) {U : Set (ι → ℝ)} (hU : IsLowerSet U) :
    ∀ᵐ x ∂axes a, ∀ᶠ y in 𝓝 x, y ∈ U ↔ x ∈ interior U := by
  have h : ∀ᵐ x ∂axes a, x ∉ frontier U := by
    simpa [ae_iff] using axes_ac a hU.null_frontier
  filter_upwards [h] with x hx
  by_cases hi : x ∈ interior U
  · filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    exact iff_of_true hy hi
  have hc : x ∈ (closure U)ᶜ := fun h' => hx ⟨h', hi⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
  exact iff_of_false (fun e => hy (subset_closure e)) hi

lemma tendsto_count (ha : ∀ i, 0 < a i) {U : Set (ι → ℝ)} (hU : IsLowerSet U) :
    Tendsto (fun d => (Nat.card {j : Grid d // mid a j ∈ U} : ℝ) / ∏ i, (d i : ℝ))
      (Filter.pi fun _ => atTop) (𝓝 ((axes a).real U)) := by
  simp_rw [← region_measure ha]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
  rw [measure_congr (show U =ᵐ[axes a] interior U from
    (ae_stable a hU).mono fun _ h => propext h.self_of_nhds)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
    isOpen_interior.measurableSet (fun _ => measurable_region ..)
  filter_upwards [ae_stable a hU, ae_cover ha] with x hx hx'
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hx

  have ev : ∀ᶠ d : ι → ℕ in Filter.pi fun _ => atTop, ∀ i, 0 < d i ∧ a i / d i < ε := by
    refine eventually_all.mpr fun i =>
      (tendsto_eval_pi (fun _ => atTop (α := ℕ)) i).eventually
      (show ∀ᶠ n : ℕ in atTop, 0 < n ∧ a i / n < ε from ?_)
    exact (eventually_gt_atTop 0).and
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε))
  filter_upwards [ev] with d hd
  have iff_mem (j : Grid d) (hj : x ∈ cell a j) :
      mid a j ∈ U ↔ x ∈ interior U :=
    h ((dist_pi_lt_iff hε).mpr fun i =>
      (dist_mid (ha i) _ (hj i trivial)).trans_lt (hd i).2)
  rw [region, mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact (iff_mem j.val hj).mp j.property
  · intro hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hx' d fun i => (hd i).1)
    exact ⟨⟨j.val, (iff_mem j.val hj).mpr hxU⟩, hj⟩

end Midpoint

/-! ## Slot counts -/

open Tape

variable {ι : Type}

lemma Slot.count_ages (s : Slot ι) (U : Set (ι → ℝ)) :
    Nat.card {x : s.idx // s.ages x ∈ U} =
      s.aux * Nat.card {j : Midpoint.Grid s.deg // Midpoint.mid s.span j ∈ U} := by
  have e : {x : s.idx // s.ages x ∈ U} ≃
      Fin s.aux × {j : Midpoint.Grid s.deg // Midpoint.mid s.span j ∈ U} :=
    { toFun := fun x => (x.val.1, ⟨x.val.2, x.property⟩)
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

variable [Fintype ι] [DecidableEq ι]

lemma Rack.tendsto_count {M : WeightPlan} (r : Rack M ι) (hr : r.shape.Valid)
    {U : Set (ι → ℝ)} (hU : IsLowerSet U) :
    Tendsto (fun k => (Nat.card {x : (r.slot k).idx // (r.slot k).ages x ∈ U} : ℝ) / M.val k)
      limFilter (𝓝 (r.dim.ratio * (axes r.span).real U)) := by
  refine (r.dim.tendsto_ratio.mul
    ((Midpoint.tendsto_count hr.pos hU).comp (tendsto_pi.mpr hr.tendsto_deg))).congr' ?_
  have ev : ∀ᶠ k in limFilter, ∀ i, 0 < r.deg k i :=
    eventually_all.mpr fun i => (hr.tendsto_deg i).eventually (eventually_gt_atTop 0)
  filter_upwards [ev] with k hk
  have h : 0 < ∏ i, (r.deg k i : ℝ) := Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hk i)
  simp only [Slot.card_idx, Slot.count_ages, Shape.slot, Function.comp_apply,
    Nat.cast_mul, Nat.cast_prod]
  field_simp

/-! ## Unary prefixes -/

section
variable {κ : Type}

namespace Slot
variable (s : Slot κ)

/-- Number of positions through depth d. -/
def count (i : κ) (d : ℝ) : ℕ :=
  if 0 < s.span i then min (s.deg i) ⌊d * s.deg i / s.span i + 1/2⌋₊ else 0

lemma count_le (i : κ) (d : ℝ) : s.count i d ≤ s.deg i := by
  unfold count; split <;> simp

lemma pos_le_iff (i : κ) (ha : 0 < s.span i) (d : ℝ) (j : Fin (s.deg i)) :
    s.pos i j ≤ d ↔ j.val < s.count i d := by
  have hn := j.pos
  rw [count, ite_eq_left ha, lt_min_iff, and_iff_right j.isLt, ← Nat.succ_le_iff,
    Nat.le_floor_iff' (Nat.succ_ne_zero _)]
  unfold pos mid
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀' ha]
  push_cast
  constructor <;> intro <;> linarith

lemma count_close {i : κ} (ha : 0 < s.span i) {d : ℝ} (hd : d ∈ Icc 0 (s.span i)) :
    |(s.count i d : ℝ) - d * s.deg i / s.span i| ≤ 1 / 2 := by
  have hh : d * s.deg i / s.span i ≤ s.deg i := by
    rw [div_le_iff₀' ha]
    exact mul_le_mul_of_nonneg_right hd.2 (by positivity)

  set x := d * s.deg i / s.span i
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hd.1 (by positivity)) ha.le
  rw [count, ite_eq_left ha]
  change |(min (s.deg i) ⌊x+1/2⌋₊ : ℕ) - x| ≤ _
  rw [abs_sub_le_iff, Nat.cast_min]
  exact ⟨sub_le_iff_le_add'.mpr ((min_le_right _ _).trans (Nat.floor_le (by positivity))),
    sub_le_comm.mp (le_min (by linarith) (by linarith [Nat.sub_one_lt_floor (x+1/2)]))⟩

lemma ages_indoor (ha : ∀ i, 0 < s.span i) (x : s.idx) : indoor s.span (s.ages x) :=
  fun i => s.pos_mem i (ha i) _

end Slot

variable {s : Shape κ}

lemma Shape.Valid.tendsto_count (hs : s.Valid) {i : κ} {d : ℝ} (hd : d ∈ Icc 0 (s.span i)) :
    Tendsto (fun k => ((s.slot k).count i d : ℝ) / n k) limFilter (𝓝 d) := by
  have h := ((hs.tendsto i).const_mul d).div_const (s.span i)
  rw [mul_div_cancel_right₀ _ (hs.pos i).ne'] at h
  refine h.congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_const_nhds (x := (1/2:ℝ)) |>.div_atTop
    tendsto_n_real)

  intro k
  rw [← mul_div_assoc, div_right_comm, dist_comm, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos (n_pos_real k)]
  exact div_le_div_of_nonneg_right ((s.slot k).count_close (hs.pos i) hd) (n_pos_real k).le

lemma Shape.Valid.eventually_pos (hs : s.Valid) (i : κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in limFilter, ∀ j, |(s.slot k).pos i j - j.val / (n k : ℝ)| < ε := by
  have h := ((tendsto_const_nhds (x := s.span i)).sub (hs.tendsto i)).abs.add
    ((tendsto_const_nhds (x := (1/2 : ℝ))).div_atTop tendsto_n_real)
  rw [sub_self, abs_zero, add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with k hk j
  have hn : 0 < (s.deg k i : ℝ) := Nat.cast_pos.mpr j.pos
  have hc := Slot.mid_mem zero_lt_one j
  have e : (s.slot k).pos i j - j.val / (n k : ℝ) =
      (s.span i - s.deg k i / (n k : ℝ)) * Slot.mid 1 j + (1/2 : ℝ) / n k := by
    simp only [Slot.pos, Shape.slot, Slot.mid]
    field_simp
    ring
  rw [e]
  apply (abs_add_le ..).trans_lt
  rw [abs_mul, abs_of_pos hc.1, abs_of_pos (div_pos (by norm_num) (n_pos_real k))]
  exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hc.2.le) le_rfl).trans_lt hk

end

end OAI.NumberTheory.BSD.RADCOM.Jet
