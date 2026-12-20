module

public import OAI.NumberTheory.HeckeWeil.AR.Ramp
public import OAI.NumberTheory.HeckeWeil.AR.Layers
public import OAI.NumberTheory.HeckeWeil.AR.ClipMetric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

attribute [local instance] displAPI IndicatorObj.intrinsic

namespace Recognition

variable {X : Type*} [BTCone X] {x y : X} {a b s t : ℝ}

/-- Level via ramp limit. -/
def level (x : X) (t : ℝ) : IndicatorObj X := ⟨_, break_ind x t⟩

lemma len_level (x : X) (t : ℝ) :
    len (level x t) = (displ 0 x).real (Ici t) := break_len x t

lemma tail (x : X) : tailLen (level x) = Layers.tail (displ 0 x) := by
  ext
  rw [tailLen, len_level, IndicatorObj.total_intrinsic, Layers.tail, displ_mass]

lemma anti (x : X) : Antitone (level x) := fun _ _ h => break_anti x h

lemma isFil (x : X) : IsFil (level x) where
  anti := anti x
  left t := by
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have h := (Layers.tail_left (displ 0 x) t).tendsto
    simp only [← len_level] at h
    have e := h.sub_const (len (level x t))
    rw [sub_self] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [dist_eq_d1, d1_of_ge (anti x hs)]
  tail := by rw [tail]; exact Layers.tail_both (displ_int ..) (displ_sq ..)

lemma length (x : X) : len x = ∫ t, tailLen (level x) t := by
  rw [tail, (Layers.tail_mean (displ_int ..)).2, displ_mean, len_zero, sub_zero]

lemma level_sup (x y : X) (t : ℝ) :
    level (x ⊔ y) t = level x t ⊔ level y t := IndicatorObj.ext (break_sup ..)

lemma level_inf (x y : X) (t : ℝ) :
    level (x ⊓ y) t = level x t ⊓ level y t := IndicatorObj.ext (break_inf ..)

lemma mono (h : x ≤ y) (t : ℝ) : level x t ≤ level y t :=
  inf_eq_left.mp (by rw [← level_inf, inf_eq_left.mpr h])

/-- Order reflection by length formula and compatibility with meet. -/
lemma order : x ≤ y ↔ ∀ t, level x t ≤ level y t := by
  refine ⟨mono, fun h => inf_eq_left.mp (eq_of_len_eq inf_le_left ?_)⟩
  have e : level (x ⊓ y) = level x := funext fun t => by rw [level_inf, inf_eq_left.mpr (h t)]
  rw [length, length x, e]

lemma ext (h : ∀ t, level x t = level y t) : x = y :=
  le_antisymm (order.mpr fun t => (h t).le) (order.mpr fun t => (h t).ge)

lemma level_zero (t : ℝ) : level (0 : X) t = if t ≤ 0 then ⊤ else ⊥ := by
  apply IndicatorObj.ext
  change breakPoint _ _ = _
  rw [isInd_zero.break_eq]
  split_ifs <;> rfl

lemma level_shift (x : X) (s t : ℝ) :
    level (shift x s) t = level x (t - s) := IndicatorObj.ext (break_shift ..)

lemma level_dil (hs : 0 < s) (x : X) (t : ℝ) :
    level (dil s x) t = level x (t / s) := IndicatorObj.ext (break_dil x hs t)

lemma level_indicator (U : IndicatorObj X) (t : ℝ) :
    level U.val t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥ := by
  apply IndicatorObj.ext
  change breakPoint _ _ = _
  rw [U.good.break_eq]
  split_ifs <;> rfl

lemma level_anchor (s t : ℝ) : level (anchor s : X) t = if t ≤ s then ⊤ else ⊥ := by
  simp only [anchor, level_shift, level_zero, sub_nonpos]

lemma level_clip (x : X) (a b t : ℝ) :
    level (clip x a b) t = if t ≤ a then ⊤ else if t ≤ b then level x t else ⊥ := by
  rw [clip, level_sup, level_inf, level_anchor, level_anchor]
  split_ifs <;> simp

/-- Lower and upper barrier building block: two-score flag (when `a < b`). -/
def jump (a b : ℝ) (U : IndicatorObj X) := shift (dil (b - a) U.val) a

lemma level_jump (h : a < b) (U : IndicatorObj X) (t : ℝ) :
    level (jump a b U) t = if t ≤ a then ⊤ else if t ≤ b then U else ⊥ := by
  have hp := sub_pos.mpr h
  simp only [jump, level_shift, level_dil hp, level_indicator,
    div_le_iff₀ hp, zero_mul, sub_nonpos, one_mul, sub_le_sub_iff_right]

variable {f : ℝ → IndicatorObj X}

lemma jump_compare (h : Antitone f) (hs : s ∈ Ioc a b) (ht : t ∈ Ioo a b) :
    jump a s (f s) ≤ jump t b (f t) := by
  apply order.mpr
  intro u
  rw [level_jump hs.1, level_jump ht.2]
  by_cases hu : u ≤ t
  · rw [ite_eq_left hu]; exact le_top
  rw [ite_eq_right hu, ite_eq_right (ht.1.trans (not_le.mp hu)).not_ge]
  split
  · rename_i he
    rw [ite_eq_left (he.trans hs.2)]
    exact h ((not_le.mp hu).le.trans he)
  · exact bot_le

/-- Realize the clipped filtration: fit between lower and upper barriers.
This forces the levels by left continuity. -/
lemma bounded_exists (hf : IsFil f) (hab : a < b) :
    ∃ x : X, ∀ t, level x t = if t ≤ a then ⊤ else if t ≤ b then f t else ⊥ := by
  let := WBT.cond X
  let g (s : Ioc a b) := jump a s (f s)
  let y := ⨆ s, g s
  have : Nonempty (Ioc a b) := ⟨⟨b, hab, le_rfl⟩⟩
  have hb : BddAbove (range g) := by
    obtain ⟨t, ht, ht'⟩ := exists_between hab
    exact ⟨_, forall_mem_range.mpr fun s => jump_compare hf.anti s.2 ⟨ht, ht'⟩⟩
  refine ⟨clip y a b, fun t => ?_⟩
  rw [level_clip]
  split_ifs with hn ht
  · rfl
  · have h := not_le.mp hn
    apply le_antisymm
    · apply ge_of_tendsto (((hf.left t).mono Iio_subset_Iic_self).tendsto)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with u hu hau
      have hub := (mem_Iio.mp hu).trans_le ht
      have hy : y ≤ jump u b (f u) := ciSup_le fun s => jump_compare hf.anti s.2 ⟨hau, hub⟩
      have k := mono hy t
      rwa [level_jump hub, ite_eq_right (mem_Iio.mp hu).not_ge, ite_eq_left ht] at k
    · have k := mono (show jump a t (f t) ≤ y from le_ciSup hb ⟨t, h, ht⟩) t
      rwa [level_jump h, ite_eq_right hn, ite_eq_left le_rfl] at k
  · rfl

/-- `x` realizes the filtration clipped to `[-r,r]`. -/
def Window (x : X) (f : ℝ → IndicatorObj X) (r : ℝ) : Prop :=
  ∀ t, level x t = if t ≤ -r then ⊤ else if t ≤ r then f t else ⊥

/-- Norm bound by tail integration. -/
lemma size_window (hf : IsFil f) {r : ℝ} (hr : 0 < r) (h : Window x f r) :
    size x ^ 2 ≤ 2 * ∫ t, ‖(1 + |t|) * tailLen f t‖ := by
  have e := Layers.tail_square (displ_sq 0 x)
  rw [← tail, displ_area, area_bt, dist_origin_left] at e
  rw [← e.2, ← integral_const_mul]
  apply integral_mono e.1 (hf.tail.norm.const_mul 2)
  intro t
  have k : tailLen (level x) t = 0 ∨ tailLen (level x) t = tailLen f t := by
    rw [tailLen, h]
    by_cases hlo : t ≤ -r
    · left; rw [ite_eq_left hlo, ite_eq_left (show t ≤ 0 by linarith), len_top, sub_self]
    rw [ite_eq_right hlo]
    by_cases hi : t ≤ r
    · right; rw [ite_eq_left hi]; rfl
    · left; rw [ite_eq_right hi, ite_eq_right (show ¬t ≤ 0 by linarith), len_bot, sub_self]
  dsimp only
  rcases k with k | k
  · rw [k, mul_zero]; positivity
  · rw [k, mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 1 + |t| by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Realize any filtration. Points representing its clips have bounded norm,
and are compatible by uniqueness and clipping formulas. Thus Cauchy
(clipping is projection). Read the limit by clipping back. -/
lemma surjective (hf : IsFil f) : ∃ x, level x = f := by
  have p (r : Ioi (0 : ℝ)) : -(r : ℝ) < (r : ℝ) :=
    (neg_neg_of_pos r.2).trans r.2
  choose g hg using fun r : Ioi (0 : ℝ) => show ∃ x, Window x f r.val from bounded_exists hf (p r)
  have clip_eq (r s : Ioi (0 : ℝ)) (hrs : r ≤ s) : clip (g s) (-r) r = g r := by
    apply ext
    intro t
    have e : (r : ℝ) ≤ s := hrs
    rw [level_clip, hg s, hg r]
    split_ifs <;> first | rfl | exfalso; linarith
  have hb : BddAbove (range (fun r => size (g r) ^ 2)) :=
    ⟨_, forall_mem_range.mpr fun r => size_window hf r.2 (hg r)⟩
  have hc : CauchySeq g := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup
      (sub_lt_self (⨆ r, size (g r) ^ 2) (sq_pos_of_pos he))
    refine ⟨r, fun s hrs => lt_of_pow_lt_pow_left₀ 2 he.le ?_⟩
    have h := (projects_clip (g s) (p r).le).sq_le
      (show InCap (-r) r (0 : X) from
        ⟨anchor_nonpos (neg_nonpos.mpr (le_of_lt r.2)), anchor_nonneg (le_of_lt r.2)⟩)
    rw [clip_eq r s hrs, dist_origin, dist_origin] at h
    linarith [le_ciSup hb s]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, ?_⟩
  funext t
  let r : Ioi (0 : ℝ) := ⟨|t| + 1, by change (0 : ℝ) < _; positivity⟩
  have he : clip x (-r) r = g r :=
    tendsto_nhds_unique_of_eventuallyEq
      (hx.clip tendsto_const_nhds tendsto_const_nhds) tendsto_const_nhds
      ((eventually_ge_atTop r).mono (fun s hrs => clip_eq r s hrs))
  have hm : |t| < r := lt_add_one _
  obtain ⟨hl, hu⟩ := abs_lt.mp hm
  have k := hg r t
  rw [← he, level_clip] at k
  simpa only [ite_eq_right hl.not_ge, ite_eq_left hu.le] using k

lemma reads : ReadsCuts level (IndicatorObj.val (X := X)) where
  isFil_cut := isFil
  exists_cut _ := surjective
  le_iff_cut := order
  len_eq_cut := length
  cut_zero := level_zero
  cut_shift := level_shift
  cut_dil := level_dil
  cut_ind := level_indicator

end Recognition

lemma recognitionAPI : RecognitionAPI where
  recognize _ _ := ⟨IndicatorObj.intrinsic, Recognition.level, Recognition.reads⟩

end OAI.NumberTheory.HeckeWeil.AR
