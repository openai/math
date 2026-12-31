module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousStripCoordinate
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.ISum
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Patches
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
import OAI.Analysis.AsymptoticField.KSet

/-!
# The continuous-through-the-layer coordinate

* The grid: pins have a successor (except at the outer edge); rank separates them.
* Offsets are a compact set; pins cover the label interval. Any short jump changing
  pins crosses to a neighbor (`StripGridPoint.crosses`).
* Local coordinates identify each strip interval with the q-band, including margins.
* Fields in a physical strip may be given via a virtual cell height coordinate.
  Glue across the hyperfinite grid of these strips to unroll a single regular field.
  Matching in a collar around each seam lets the two readings agree as germs;
  joint control with virtual height affords a near-internal finite-system glue over
  compact label domains (`regularOn_of_pin` via `regularOn_of_patches`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

/-! ## Grid -/

namespace StripGridPoint

omit [Scale] in
private theorem strip_next : ∀ i : Strip, i = .rf ∨ ∃ j : Strip, i.rank + 1 = j.rank := by
  decide

private theorem strip_bounds (i : Strip) : (i.rank : 𝓡) ∈ Icc 0 8 := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  exact_mod_cast (show i.rank ≤ 8 by cases i <;> decide)

omit [Scale] in
private theorem block_next : ∀ i : Block, i = .outer ∨ ∃ j : Block, i.rank + 1 = j.rank := by
  decide

theorem block_offset_eq {i j : Block} (h : i.rank + 1 = j.rank) :
    i.offset + i.len = j.offset := by
  cases i <;> cases j <;> cases h <;> simp [Block.offset, Block.len] <;> ring

theorem eta_pos : 0 < eta := cpowN_pos _

theorem eta_len (i : Block) : eta ≤ i.len := by
  cases h : i.edge
  · exact eta_le_one.trans_eq (Block.len_eq_one h).symm
  · exact (Block.len_eq_eta h).symm.le

theorem block_offset_le {i j : Block} (h : i.rank < j.rank) :
    i.offset + i.len ≤ j.offset := by
  induction e : j.rank - i.rank using Nat.strong_induction_on generalizing i with
  | h n ih =>
    rcases block_next i with rfl | ⟨k, hk⟩
    · exact ((show ∀ j : Block, j.rank ≤ Block.outer.rank by decide) j).not_gt h |>.elim
    rw [block_offset_eq hk]
    rcases lt_or_eq_of_le (show k.rank ≤ j.rank by omega) with h' | h'
    · exact le_trans (le_add_of_nonneg_right (eta_pos.le.trans (eta_len k)))
        (ih (j.rank - k.rank) (by omega) h' rfl)
    · rw [Block.rank_injective h']

theorem grid_space {y z : 𝓡} (hy : y / eta ∈ cInt) (hz : z / eta ∈ cInt)
    (h : y < z) : y + eta ≤ z := by
  rw [← div_le_div_iff_of_pos_right eta_pos, add_div, div_self eta_pos.ne',
    cInt_succ_le_iff hy hz, div_lt_div_iff_of_pos_right eta_pos]
  exact h

private theorem rank_space {p p' : StripGridPoint}
    (h : p.block.offset + p.y + eta ≤ p'.block.offset + p'.y) :
    p.rank + 1 ≤ p'.rank := by
  rw [← div_le_div_iff_of_pos_right eta_pos, add_div, div_self eta_pos.ne'] at h
  let a := (p.block.offset + p.y) / eta
  let b := (p'.block.offset + p'.y) / eta
  change a + 1 ≤ b at h
  change a * 9 + _ + 1 ≤ b * 9 + _
  linarith only [h, (strip_bounds p.strip).2, (strip_bounds p'.strip).1]

private theorem rank_space_block {p p' : StripGridPoint} (h : p.block.rank < p'.block.rank) :
    p.rank + 1 ≤ p'.rank := by
  apply rank_space
  rw [add_assoc]
  exact (add_le_add le_rfl p.le).trans
    ((block_offset_le h).trans (le_add_of_nonneg_right p'.nonneg))

variable {p p' : StripGridPoint}

theorem rank_sep (h : p ≠ p') : p.rank + 1 ≤ p'.rank ∨ p'.rank + 1 ≤ p.rank := by
  rcases lt_trichotomy p.block.rank p'.block.rank with hb | hb | hb
  · exact .inl (rank_space_block hb)
  · replace hb := Block.rank_injective hb
    rcases lt_trichotomy p.y p'.y with hy | hy | hy
    · left
      apply rank_space
      rw [hb, add_assoc]
      exact add_le_add le_rfl (grid_space p.grid p'.grid hy)
    · unfold rank
      rw [hb, hy, add_assoc, add_assoc _ _ (1 : 𝓡)]
      rcases lt_trichotomy p.strip.rank p'.strip.rank with hs | hs | hs
      · left; exact add_le_add le_rfl (by exact_mod_cast hs)
      · exact False.elim (h (StripGridPoint.ext hb hy (Strip.rank_injective hs)))
      · right; exact add_le_add le_rfl (by exact_mod_cast hs)
    · right
      apply rank_space
      rw [hb, add_assoc]
      exact add_le_add le_rfl (grid_space p'.grid p.grid hy)
  · exact .inr (rank_space_block hb)

abbrev width := eta * qBand.len

theorem eta_le_width : eta ≤ width :=
  le_mul_of_one_le_right eta_pos.le (by change (1 : 𝓡) ≤ 4 - 1 / 2; norm_num)

theorem width_pos : 0 < width := eta_pos.trans_le eta_le_width

theorem offset_sep (h : p ≠ p') :
    p.offset + width ≤ p'.offset ∨ p'.offset + width ≤ p.offset := by
  simp only [offset, ← add_one_mul, mul_le_mul_iff_left₀ width_pos]
  exact rank_sep h

theorem Adj.rank (h : p.Adj p') : p.rank + 1 = p'.rank := by
  have aux (h₁ : p.block.offset + p.y + eta = p'.block.offset + p'.y)
      (hs : p.strip = .rf) (hs' : p'.strip = .lf) : p.rank + 1 = p'.rank := by
    rw [StripGridPoint.rank, StripGridPoint.rank, hs, hs', ← h₁,
      add_div (_ + _), div_self eta_pos.ne', add_mul]
    simp only [Strip.rank, Nat.cast_ofNat, Nat.cast_zero, one_mul, add_zero, add_assoc]
    norm_num
  cases h with
  | strip hb hy hs =>
      rw [StripGridPoint.rank, StripGridPoint.rank, hb, hy, ← hs, Nat.cast_add, Nat.cast_one, add_assoc]
  | cell hb hy hs hs' => exact aux (by rw [hb, add_assoc, hy]) hs hs'
  | block hb hy hy' hs hs' =>
      exact aux (by rw [add_assoc, hy, hy', add_zero, block_offset_eq hb]) hs hs'

theorem Adj.offset (h : p.Adj p') : p.offset + width = p'.offset := by
  rw [StripGridPoint.offset, StripGridPoint.offset, ← add_one_mul, h.rank]

theorem first_offset : first.offset = 0 := by
  simp [offset, rank, first, Block.offset, Strip.rank]

theorem last_offset : last.offset + width = wide.hi := by
  simp only [offset, rank, last, Block.offset, Strip.rank, wide, add_zero,
    Nat.cast_ofNat, width]
  field_simp [eta_pos.ne']
  ring

theorem eta_divides_one : 1 / eta ∈ cInt := by
  have h (k : ℕ) : cpowN (1e100 * k) ∈ cInt := by
    refine ⟨fun i => ((Scale.grain i ^ k : ℕ) : ℤ), ?_⟩
    simpa only [Int.cast_natCast, Scale.cast_grain_pow] using represents_cpowN (1e100 * k)
  rw [one_div, ← cpowN_neg,
    show -Ex.eta = 1e100 * ((10 ^ 7 : ℕ) : ℝ) by norm_num [Ex.eta]]
  exact h _

theorem eta_divides_len (b : Block) : b.len / eta ∈ cInt := by
  cases h : b.edge
  · rw [Block.len_eq_one h]
    exact eta_divides_one
  · rw [Block.len_eq_eta h, div_self eta_pos.ne']
    exact one_mem _

theorem exists_next (h : p ≠ last) : ∃ p', p.Adj p' := by
  rcases strip_next p.strip with hs | ⟨i, hi⟩
  · have hg : (p.y + eta) / eta ∈ cInt := by
      rw [add_div, div_self eta_pos.ne']; exact add_mem p.grid (one_mem _)
    rcases lt_or_eq_of_le p.le with hy | hy
    · refine ⟨⟨p.block, p.y + eta, .lf, hg, add_nonneg p.nonneg eta_pos.le,
        grid_space hg (eta_divides_len _) hy⟩, .cell rfl rfl hs rfl⟩
    rcases block_next p.block with hb | ⟨b, hb⟩
    · rw [hb, Block.len] at hy
      exact False.elim (h (StripGridPoint.ext hb (by simpa [last] using hy) hs))
    · exact ⟨⟨b, 0, .lf, by simp, le_rfl, by simpa using eta_len b⟩, .block hb hy rfl hs rfl⟩
  · exact ⟨{ p with strip := i }, .strip rfl rfl hi⟩

end StripGridPoint

/-! ## Coverage -/

namespace StripGridPoint

/-- Version of offset for the virtual cell heights. -/
def voff (b : Block) (i : Strip) (y : 𝓡) :=
  ((b.offset + y) / eta * 9 + i.rank) * width

theorem regular_voff (b : Block) (i : Strip) : Regular (voff b i) := by
  unfold voff Regular
  simp only [div_eq_mul_inv]
  fun_prop

/-- Virtual cell height restricted to the sampled grid. -/
def gridSet (b : Block) : Set 𝓡 :=
  { y | y / eta ∈ cInt ∧ 0 ≤ y ∧ y + eta ≤ b.len }

theorem y_gridSet (p : StripGridPoint) : p.y ∈ gridSet p.block := ⟨p.grid, p.nonneg, p.le⟩

theorem grid_compact (b : Block) : KSet (gridSet b) := by
  have ee := eta_pos.ne'
  have eq : gridSet b = (· * eta) '' irange 0 ((b.len - eta) / eta) := by
    ext y
    constructor
    · rintro ⟨hy, l, r⟩
      exact ⟨_, ⟨hy, div_nonneg l eta_pos.le,
        (div_le_div_iff_of_pos_right eta_pos).mpr (le_sub_iff_add_le.mpr r)⟩,
        div_mul_cancel₀ _ ee⟩
    · rintro ⟨k, ⟨hk, l, r⟩, rfl⟩
      exact ⟨by rw [mul_div_cancel_right₀ _ ee]; exact hk,
        mul_nonneg l eta_pos.le, le_sub_iff_add_le.mp ((le_div_iff₀ eta_pos).mp r)⟩
  rw [eq]
  exact kSet_irange.image (by fun_prop)

theorem offset_compact : KSet (range offset) := by
  have eq : range offset = ⋃ b, ⋃ i, voff b i '' gridSet b := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.block, p.strip, p.y, p.y_gridSet, rfl⟩
    · rintro ⟨b, i, y, ⟨h, l, r⟩, rfl⟩
      exact ⟨⟨b, y, i, h, l, r⟩, rfl⟩
  rw [eq]
  exact KSet.iUnion fun b => KSet.iUnion fun i =>
    (grid_compact b).image ((regular_voff b i).ni.mono (subset_univ _))

theorem offset_nonneg (p : StripGridPoint) : 0 ≤ p.offset := by
  unfold offset rank
  have e := eta_pos
  have off (i : Block) : 0 ≤ i.offset := by cases i <;> rw [Block.offset] <;> positivity
  have b := off p.block
  have := p.nonneg
  apply mul_nonneg _ width_pos.le
  positivity

theorem offset_end (p : StripGridPoint) : p.offset + width ≤ wide.hi := by
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := offset_compact.exists_isMaxOn (range_nonempty _) NearlyInternalOn.id
  have le (r : StripGridPoint) : r.offset ≤ q.offset := hq (mem_range_self r)
  by_cases h : q = last
  · rw [← last_offset, ← h]
    exact add_le_add (le p) le_rfl
  obtain ⟨r, hr⟩ := exists_next h
  exact False.elim (not_le.mpr ((lt_add_of_pos_right _ width_pos).trans_eq hr.offset) (le r))

theorem width_end : width ≤ wide.hi := by simpa [first_offset] using first.offset_end

attribute [local fun_prop] NearlyInternalOn.min NearlyInternalOn.max

def clip (w : 𝓡) := min (max w 0) wide.hi

theorem ni_clip : NearlyInternal clip := by
  unfold clip NearlyInternal
  fun_prop

theorem clip_mem (w : 𝓡) : clip w ∈ Icc wide.lo wide.hi :=
  ⟨le_min (le_max_right _ _) wide.lo_le, min_le_right _ _⟩

theorem clip_eq_self {w : 𝓡} (h : w ∈ Icc wide.lo wide.hi) : clip w = w := by
  rw [clip, max_eq_left (show 0 ≤ w from h.1), min_eq_left h.2]

variable {p q : StripGridPoint} {v w : 𝓡}

theorem after_first (h : p ≠ first) : width ≤ p.offset :=
  (offset_sep h).elim
    (fun h => False.elim (not_le.mpr (add_pos_of_nonneg_of_pos p.offset_nonneg width_pos)
      (h.trans_eq first_offset)))
    (fun h => by simpa [first_offset] using h)

theorem before_last (h : p ≠ last) : width ≤ wide.hi - (p.offset + width) := by
  obtain ⟨q, a⟩ := exists_next h
  rw [a.offset]
  exact le_sub_iff_add_le'.mpr q.offset_end

theorem Covers.eq_first (h : p.Covers w) (hw : w < width) : p = first := by
  by_contra ne
  exact hw.not_ge ((after_first ne).trans (h.1.resolve_left ne))

theorem Covers.eq_last (h : p.Covers w) (hw : wide.hi - w < width) : p = last := by
  by_contra ne
  exact hw.not_ge ((before_last ne).trans (sub_le_sub le_rfl (h.2.resolve_left ne)))

/-- Use a strip containing the label, continuing with the outermost pins
beyond the label band. -/
theorem covers_iff : p.Covers w ↔ clip w ∈ Icc p.offset (p.offset + width) := by
  have h0 : p.offset ≤ 0 ↔ p = first :=
    ⟨fun h => of_not_not fun ne => width_pos.not_ge ((after_first ne).trans h),
      by rintro rfl; exact first_offset.le⟩
  have h1 : wide.hi ≤ p.offset + width ↔ p = last :=
    ⟨fun h => of_not_not fun ne => width_pos.not_ge ((before_last ne).trans (sub_nonpos.mpr h)),
      by rintro rfl; exact last_offset.ge⟩
  simp only [clip, mem_Icc, le_min_iff, le_max_iff, min_le_iff, max_le_iff, h0, h1,
    add_nonneg p.offset_nonneg width_pos.le,
    (le_add_of_nonneg_right width_pos.le).trans p.offset_end, and_true]
  exact and_congr or_comm or_comm

/-- Crossing to a different pin with small cost means being at a seam. -/
theorem crosses (hp : p.Covers v) (hq : q.Covers w)
    (hlt : p.offset + width ≤ q.offset)
    {δ : ℝ} (hc : ‖w - v‖ ≤ δ) (hd : δ < ‖width‖) :
    p.Adj q ∧ ‖w - q.offset‖ ≤ δ ∧ ‖v - q.offset‖ ≤ δ := by
  have np : p ≠ last := by
    rintro rfl
    rw [last_offset] at hlt
    exact not_le.mpr ((lt_add_of_pos_right _ width_pos).trans_le q.offset_end) hlt
  have nq : q ≠ first := by
    rintro rfl
    rw [first_offset] at hlt
    exact not_le.mpr (add_pos_of_nonneg_of_pos p.offset_nonneg width_pos) hlt
  have vp := hp.2.resolve_left np
  have vq := vp.trans hlt
  have qw := hq.1.resolve_left nq
  refine ⟨?_, (norm_mono (sub_nonneg.mpr qw) (sub_le_sub le_rfl vq)).trans hc, ?_⟩
  · obtain ⟨r, hr⟩ := exists_next np
    suffices r = q by rwa [← this]
    by_contra h
    rw [hr.offset] at hlt vp
    rcases offset_sep h with h | h
    · have hw := norm_mono width_pos.le
        (le_sub_iff_add_le'.mpr ((add_le_add vp le_rfl).trans (h.trans qw)))
      exact hd.not_ge (hw.trans hc)
    · exact not_le.mpr (lt_add_of_pos_right _ width_pos) (h.trans hlt)
  · rw [norm_sub_rev]
    exact (norm_mono (sub_nonneg.mpr vq) (sub_le_sub qw le_rfl)).trans hc

end StripGridPoint

open StripGridPoint

theorem readPin_covers (w : 𝓡) : (readPin w).Covers w := by
  apply Classical.epsilon_spec (p := fun p : StripGridPoint => p.Covers w)
  rcases le_or_gt w first.offset with h | h
  · exact ⟨first, .inl rfl, .inr (h.trans (le_add_of_nonneg_right width_pos.le))⟩
  -- Maximize offset among pins starting before w, also allowing equality.
  obtain ⟨K, k, l, r⟩ := offset_compact.superlevel NearlyInternalOn.id.neg (-w)
  obtain ⟨x, hx, m⟩ := k.exists_isMaxOn
    ⟨_, l ⟨mem_range_self first, neg_lt_neg h⟩⟩ NearlyInternalOn.id
  obtain ⟨⟨p, rfl⟩, le⟩ := r hx
  refine ⟨p, .inr (neg_le_neg_iff.mp le), or_iff_not_imp_left.mpr ?_⟩
  refine fun ne => le_of_not_gt fun h => ?_
  obtain ⟨q, a⟩ := exists_next ne
  rw [a.offset] at h
  exact ((lt_add_of_pos_right _ width_pos).trans_eq a.offset).not_ge
    (m (l ⟨mem_range_self q, neg_lt_neg h⟩))

/-! ## Local coordinates -/

namespace StripGridPoint

/-- Version for virtual cell heights. -/
def localAt (b : Block) (i : Strip) (y w : 𝓡) :=
  i.start + i.sgn * ((w - voff b i y) / eta)

theorem regular_localAt (b : Block) (i : Strip) : Regular (Function.uncurry (localAt b i)) := by
  have h := (regular_voff b i).after (S := (univ : Set (𝓡 × 𝓡))) RegularOn.id.fst
  unfold Regular Function.uncurry localAt
  simp only [div_eq_mul_inv]
  fun_prop

theorem regular_localQ (p : StripGridPoint) : Regular p.localQ :=
  (regular_localAt p.block p.strip).after ((RegularOn.const p.y).prod RegularOn.id)

theorem margin_eq : wide.margin = ‖eta‖ * qBand.margin := rfl

theorem margin_lt_width : wide.margin < ‖width‖ := by
  rw [margin_eq]
  exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr eta_pos.ne') qBand.margin_lt).trans_le
    (norm_mono eta_pos.le eta_le_width)

variable (p : StripGridPoint)

private theorem bit (i : Strip) (x : 𝓡) : i.sgn * (i.sgn * x) = x := by
  unfold Strip.sgn
  split <;> simp

@[simp] theorem coord_start (e : 𝓡) : p.coord (p.start e) = p.offset + eta * e := by
  rw [coord, start, add_sub_cancel_left, mul_assoc, bit]

@[simp] theorem coord_stop (e : 𝓡) :
    p.coord (p.stop e) = p.offset + width + eta * e := by
  have h : p.stop e = p.start (qBand.len + e) := by
    unfold stop start Strip.start Strip.stop Strip.sgn Band.len
    split <;> ring
  rw [h, coord_start, mul_add, ← add_assoc]

@[simp] theorem coord_localQ (w : 𝓡) : p.coord (p.localQ w) = w := by
  rw [localQ, coord_start, mul_div_cancel₀ _ eta_pos.ne', add_sub_cancel]

@[simp] theorem localQ_coord (q : 𝓡) : p.localQ (p.coord q) = q := by
  rw [localQ, start, coord, add_sub_cancel_left, mul_assoc, mul_div_cancel_left₀ _ eta_pos.ne',
    bit, add_sub_cancel]

theorem localQ_stop (w : 𝓡) :
    p.localQ w = p.stop ((w - (p.offset + width)) / eta) := by
  rw [← p.localQ_coord (p.stop _), coord_stop, mul_div_cancel₀ _ eta_pos.ne', add_sub_cancel]

theorem localQ_cd (w d : 𝓡) :
    HasRegularDerivAlongAt w d p.localQ ((eta * p.strip.sgn)⁻¹ * d) := by
  unfold localQ start
  simp only [div_eq_mul_inv]
  jets
  simp only [mul_inv, Strip.sgn]
  split <;> simp <;> ring

theorem norm_coord_sub (q q' : 𝓡) :
    ‖p.coord q - p.coord q'‖ = ‖eta‖ * ‖q - q'‖ := by
  rw [coord, coord, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right,
    norm_mul, norm_mul]
  unfold Strip.sgn
  split <;> simp

theorem coord_entry : p.coord p.strip.start = p.offset := by simpa using p.coord_start 0

theorem coord_exit : p.coord p.strip.stop = p.offset + width := by simpa using p.coord_stop 0

theorem coord_first : first.coord first.strip.start = 0 := first.coord_entry.trans first_offset

theorem coord_last : last.coord last.strip.stop = wide.hi := last.coord_exit.trans last_offset

variable {p} {w q : 𝓡}

theorem coord_core_iff :
    p.coord q ∈ Icc p.offset (p.offset + width) ↔ q ∈ Icc qBand.lo qBand.hi := by
  rw [mem_Icc, coord, mul_assoc, le_add_iff_nonneg_right, add_le_add_iff_left,
    mul_nonneg_iff_of_pos_left eta_pos, mul_le_mul_iff_right₀ eta_pos, mem_Icc]
  unfold Strip.sgn Strip.start Band.len
  split
  · rw [neg_one_mul, neg_sub, sub_nonneg, sub_le_sub_iff_left]
    exact and_comm
  · rw [one_mul, sub_nonneg, sub_le_sub_iff_right]

theorem coord_core (p : StripGridPoint) (hq : q ∈ Icc qBand.lo qBand.hi) :
    p.coord q ∈ Icc wide.lo wide.hi :=
  Icc_subset_Icc p.offset_nonneg p.offset_end (coord_core_iff.mpr hq)

theorem near_iff :
    ‖p.localQ w - q‖ ≤ qBand.margin ↔ ‖w - p.coord q‖ ≤ wide.margin := by
  rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr eta_pos.ne'),
    ← norm_coord_sub, coord_localQ, margin_eq]

theorem localQ_mem_iff :
    p.localQ w ∈ qBand.dom ↔
    ∃ z ∈ Icc p.offset (p.offset + width), ‖w - z‖ ≤ wide.margin := by
  constructor
  · rintro ⟨q, hq, e⟩
    exact ⟨p.coord q, coord_core_iff.mpr hq, near_iff.mp e⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨p.localQ z, (coord_core_iff (p := p)).mp (by simpa using hz), near_iff.mpr (by simpa)⟩

theorem wide_mem (h : p.localQ w ∈ qBand.dom) : w ∈ wide.dom := by
  obtain ⟨z, hz, e⟩ := localQ_mem_iff.mp h
  exact ⟨z, ⟨p.offset_nonneg.trans hz.1, hz.2.trans p.offset_end⟩, e⟩

/-- Reaching the covering strip via its margin suffices, even near the
ends of the layer. -/
theorem Covers.mem (h : p.Covers w) (hw : w ∈ wide.dom) :
    p.localQ w ∈ qBand.dom := by
  refine localQ_mem_iff.mpr ⟨clip w, covers_iff.mp h, ?_⟩
  obtain ⟨z, ⟨hz, hz'⟩, he⟩ := hw
  have hc : clip w ∈ uIcc z w :=
    ⟨le_min ((min_le_right ..).trans (le_max_left ..)) ((min_le_left ..).trans hz'),
      (min_le_left ..).trans (max_le (le_max_right ..) (hz.trans (le_max_left ..)))⟩
  exact (col_span (uIcc_subset_uIcc hc right_mem_uIcc)).trans he

theorem localQ_start_near (h : ‖w - p.offset‖ ≤ wide.margin) :
    ‖p.localQ w - p.strip.start‖ ≤ qBand.margin := by
  rwa [near_iff, coord_entry]

theorem localQ_stop_near (h : ‖w - (p.offset + width)‖ ≤ wide.margin) :
    ‖p.localQ w - p.strip.stop‖ ≤ qBand.margin := by
  rwa [near_iff, coord_exit]

theorem lt_width {x : 𝓡} (h : ‖x‖ ≤ wide.margin) : x < width :=
  lt_of_not_ge fun hn => (h.trans_lt margin_lt_width).not_ge (norm_mono width_pos.le hn)

theorem first_near (h : ‖w‖ ≤ wide.margin) :
    first.Covers w ∧ ‖first.localQ w - first.strip.start‖ ≤ qBand.margin := by
  rw [near_iff, coord_first, sub_zero]
  have c := readPin_covers w
  exact ⟨c.eq_first (lt_width h) ▸ c, h⟩

theorem last_near (h : ‖w - wide.hi‖ ≤ wide.margin) :
    last.Covers w ∧ ‖last.localQ w - last.strip.stop‖ ≤ qBand.margin := by
  rw [near_iff, coord_last]
  have c := readPin_covers w
  exact ⟨c.eq_last (lt_width (by rwa [norm_sub_rev])) ▸ c, h⟩

end StripGridPoint

/-! ## Unrolling -/

namespace StripGridPoint

/-- Relation “this grid height is legitimate (for `b`) and covers this label”.
The label here should already be clipped into the core. -/
private def atlas (b : Block) (i : Strip) : Set (𝓡 × 𝓡) :=
  {z | z.2 ∈ gridSet b ∧ z.1 ∈ Icc (voff b i z.2) (voff b i z.2 + width)}

private theorem atlas_compact (b : Block) (i : Strip) : KSet (atlas b i) := by
  let f (z : 𝓡 × 𝓡) := (voff b i z.1 + z.2, z.1)
  have h : atlas b i = f '' (gridSet b ×ˢ Icc 0 width) := by
    ext ⟨w, y⟩
    constructor
    · rintro ⟨hy, hl, hr⟩
      exact ⟨(y, w - voff b i y), ⟨hy, sub_nonneg.mpr hl, sub_le_iff_le_add'.mpr hr⟩,
        Prod.ext (add_sub_cancel _ _) rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, hl, hr⟩, he⟩
      rw [← he]
      exact ⟨hy, le_add_of_nonneg_right hl, add_le_add le_rfl hr⟩
  rw [h]
  exact ((grid_compact b).prod kSet_Icc).image
    ((((regular_voff b i).ni.after NearlyInternalOn.id.fst).add
      NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst)

end StripGridPoint

variable {X E : Type}

/-- The choice of a covering pin is immaterial, even with a displacement. -/
theorem readPin_eq {p : StripGridPoint} {v w : 𝓡} {δ : ℝ} {f : StripGridPoint → E}
    (hp : p.Covers v) (hd : δ < ‖width‖) (hc : ‖w - v‖ ≤ δ)
    (he : ∀ p q : StripGridPoint, p.Adj q → ‖w - q.offset‖ ≤ δ → f p = f q) :
    f (readPin w) = f p := by
  have hq := readPin_covers w
  rcases eq_or_ne (readPin w) p with e | e
  · rw [e]
  rcases offset_sep e with h | h
  · obtain ⟨h, _, hw⟩ := crosses hq hp h (by rwa [norm_sub_rev]) hd
    exact he _ _ h hw
  · obtain ⟨h, hw, _⟩ := crosses hp hq h hc hd
    exact (he _ _ h hw).symm

/-- If pins agree at seams then they agree as germs with `readPin`. -/
theorem readPin_germ [TopologicalSpace X] {w : X → 𝓡} {p : StripGridPoint} {x : X} {δ : ℝ}
    {f : StripGridPoint → X → E} (hp : p.Covers (w x)) (hw : ContinuousAt w x) (hd : 0 < δ)
    (he : ∀ᶠ z in 𝓝 x, ∀ p q : StripGridPoint, p.Adj q → ‖w z - q.offset‖ ≤ δ → f p z = f q z) :
    (fun z => f (readPin (w z)) z) =ᶠ[𝓝 x] f p := by
  have hpos : 0 < min δ wide.margin := lt_min hd wide.margin_pos
  filter_upwards [he, hw.eventually (Metric.ball_mem_nhds _ hpos)] with z he hz
  rw [dist_eq_norm] at hz
  exact readPin_eq (f := fun p => f p z) hp ((min_le_right _ _).trans_lt margin_lt_width)
    hz.le (fun p q h hc => he p q h (le_min_iff.mp hc).1)

theorem Seams.at_adj {f : StripGridPoint → 𝓡 → E} {δ : ℝ} (hf : Seams f δ)
    {p q : StripGridPoint} {w : 𝓡} (h : p.Adj q) (he : ‖w - q.offset‖ ≤ ‖eta‖ * δ) :
    f p (p.localQ w) = f q (q.localQ w) := by
  rw [localQ_stop, h.offset]
  apply hf h
  exact (norm_div _ _).trans_le ((div_le_iff₀' (norm_pos_iff.mpr eta_pos.ne')).mpr he)

/-- With seam match throughout the margin, evaluate on any local strip. -/
theorem Seams.unroll_eq {f : StripGridPoint → 𝓡 → E} (hf : Seams f qBand.margin)
    {p : StripGridPoint} {w : 𝓡} (hp : p.localQ w ∈ qBand.dom) :
    unroll f w = f p (p.localQ w) := by
  obtain ⟨v, hv, hd⟩ := localQ_mem_iff.mp hp
  exact readPin_eq (f := fun p => f p (p.localQ w))
    ⟨.inr hv.1, .inr hv.2⟩ margin_lt_width hd (fun _ _ => hf.at_adj)

variable {X₀ E₀ : ℕ → Type} [Model X X₀] [Model E E₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
  {s : Set X}

/-- Gluing criterion. Requires agreement of germs on any covering pin.
For obtaining the germ condition by seam agreement see `readPin_germ`. -/
theorem regularOn_of_pin {w : X → 𝓡} {f : X → E} {g : Block → Strip → 𝓡 × X → E}
    {U : Block → Strip → Set (𝓡 × X)}
    (hw : NearlyInternalOn w s) (ho : ∀ b i, IsOpen (U b i)) (hg : ∀ b i, RegularOn (g b i) (U b i))
    (ha : ∀ x ∈ s, ∀ p : StripGridPoint, p.Covers (w x) → (p.y, x) ∈ U p.block p.strip ∧
      f =ᶠ[𝓝 x] fun z => g p.block p.strip (p.y, z)) :
    RegularOn f s := by
  refine regularOn_of_patches (ι := Block × Strip) (ni_clip.after hw)
    (K := Function.uncurry atlas) (g := Function.uncurry g) (U := Function.uncurry U)
    (fun _ => atlas_compact _ _) ?_ (fun _ => ho _ _) (fun _ => hg _ _) ?_
  · intro x _
    let p := readPin (w x)
    exact ⟨(p.block, p.strip), p.y, p.y_gridSet, covers_iff.mp (readPin_covers _)⟩
  · rintro x hx ⟨b, i⟩ y ⟨hy, h⟩
    exact ha x hx ⟨b, y, i, hy.1, hy.2.1, hy.2.2⟩ (covers_iff.mpr h)

/-- Unroll with auxiliary coordinates. -/
theorem regularOn_unroll
    {g : Block → Strip → X × 𝓡 × 𝓡 → E} {δ : ℝ}
    (hs : IsOpen s) (hg : ∀ b i, RegularOn (g b i) (s ×ˢ yBand.dom ×ˢ qBand.dom))
    (hd : 0 < δ)
    (he : ∀ x ∈ s, Seams (fun p q => g p.block p.strip (x, p.y, q)) δ) :
    RegularOn (fun (z : X × 𝓡) =>
      unroll (fun p q => g p.block p.strip (z.1, p.y, q)) z.2)
      (s ×ˢ wide.dom) := by
  let r (b : Block) (i : Strip) (z : 𝓡 × X × 𝓡) :=
    (z.2.1, z.1, localAt b i z.1 z.2.2)
  have hr (b i) : Regular (r b i) :=
    RegularOn.id.snd.fst.prod (RegularOn.id.fst.prod
      ((regular_localAt b i).after (RegularOn.id.fst.prod RegularOn.id.snd.snd)))
  refine regularOn_of_pin (g := fun b i => g b i ∘ r b i)
    (U := fun b i => (r b i) ⁻¹' (s ×ˢ yBand.dom ×ˢ qBand.dom))
    NearlyInternalOn.id.snd ?_ ?_ ?_
  · exact fun b i => (hs.prod (yBand.isOpen_dom.prod qBand.isOpen_dom)).preimage
      (continuousOn_univ.mp (hr b i).continuousOn)
  · exact fun b i => (hg b i).comp ((hr b i).mono (subset_univ _)) (mapsTo_preimage _ _)
  · intro z hz p hp
    refine ⟨⟨hz.1, p.y_mem, hp.mem hz.2⟩, ?_⟩
    refine readPin_germ
      (f := fun p (z : X × 𝓡) => g p.block p.strip (z.1, p.y, p.localQ z.2))
      hp continuous_snd.continuousAt
      (mul_pos (norm_pos_iff.mpr eta_pos.ne') hd) ?_
    filter_upwards [continuous_fst.continuousAt.eventually (hs.eventually_mem hz.1)] with z hz
    exact fun p q => (he z.1 hz).at_adj

/-- Unroll without auxiliary coordinates. -/
theorem regularOn_unroll₀ {g : Block → Strip → 𝓡 × 𝓡 → E} {δ : ℝ}
    (hg : ∀ b i, RegularOn (g b i) (yBand.dom ×ˢ qBand.dom))
    (hd : 0 < δ) (he : Seams (fun p q => g p.block p.strip (p.y, q)) δ) :
    RegularOn (unroll fun p q => g p.block p.strip (p.y, q)) wide.dom :=
  (regularOn_unroll (X := 𝓡) (g := fun b i z => g b i z.2)
    isOpen_univ (fun b i => (hg b i).comp RegularOn.id.snd fun _ h => h.2)
    hd (fun _ _ => he)).comp ((RegularOn.const 0).prod RegularOn.id) (fun _ h => ⟨trivial, h⟩)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
