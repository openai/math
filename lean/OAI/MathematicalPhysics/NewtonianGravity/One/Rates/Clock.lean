module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

/-!
# Reading a block clock

From Paper I (end of the block duration argument). The solution ends are
exhausted by the clock, the diameter grows at least exponentially in the
block index, and weight summability decides explosive vs. superhyperbolic.
For the comparison of elapsed time to diameter we use Stolz–Cesàro.

We also provide the block-index API for passing from discrete to continuous
time. In particular the map from time to block index pushes the end filter
onto the whole `atTop` filter.

We derive lifetime estimates and read lower and upper powers from heights.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter Set
open scoped Topology ENNReal

variable {b : ℝ} {S t : ℕ → ℝ}

/-! ### Increments and tails -/

theorem sum_step (t : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, step t i = t j - t 0 :=
  Finset.sum_range_sub ..

theorem sum_step_add (t : ℕ → ℝ) (j k : ℕ) :
    ∑ i ∈ Finset.range k, step t (j + i) = t (j + k) - t j :=
  Finset.sum_range_sub (fun i => t (j + i)) _

theorem hasSum_step_add {T : ℝ} (ht : Monotone t)
    (hT : Tendsto t atTop (𝓝 T)) (j : ℕ) :
    HasSum (fun i => step t (j + i)) (T - t j) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (f := fun i => step t (j + i))
    (fun i => sub_nonneg.mpr (ht (Nat.le_succ (j + i))))]
  simp only [sum_step_add]
  exact (hT.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k j) tendsto_id)).sub_const _

theorem hasSum_step {T : ℝ} (ht : Monotone t)
    (hT : Tendsto t atTop (𝓝 T)) : HasSum (step t) (T - t 0) := by
  simpa only [Nat.zero_add] using hasSum_step_add ht hT 0

theorem sum_step_bounds {a u : ℝ} (h : ∀ i, step t i ∈ Icc a u) (j k : ℕ) :
    t (j + k) - t j ∈ Icc (k * a) (k * u) := by
  have e (c : ℝ) : (∑ _i ∈ Finset.range k, c) = k * c := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← sum_step_add, ← e, ← e]
  exact ⟨Finset.sum_le_sum fun i _ => (h _).1, Finset.sum_le_sum fun i _ => (h _).2⟩

theorem bounds_of_step {a u : ℝ} (ht : t 0 = 0)
    (h : ∀ i, step t i ∈ Icc a u) (j : ℕ) :
    t j ∈ Icc (j * a) (j * u) := by
  simpa only [ht, sub_zero, Nat.zero_add] using sum_step_bounds h 0 j

private theorem stolz_lower {g : ℕ → ℝ} {x y : ℝ}
    (hg : Tendsto g atTop atTop) (hpos : ∀ᶠ j in atTop, 0 < step g j)
    (h : Tendsto (fun j => step t j / step g j) atTop (𝓝 x)) (hy : y < x) :
    ∀ᶠ j in atTop, y < t j / g j := by
  obtain ⟨z, hyz, hx⟩ := exists_between hy
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hpos.and (h.eventually (lt_mem_nhds hx)))
  have hgap := hg.const_mul_atTop (sub_pos.mpr hyz)
  filter_upwards [eventually_ge_atTop i, hg.eventually (eventually_gt_atTop 0),
    hgap.eventually (eventually_gt_atTop (z * g i - t i))] with j hij hj hgap
  have hlo : z * (g j - g i) ≤ t j - t i := by
    rw [← Finset.sum_Ico_sub g hij, ← Finset.sum_Ico_sub t hij, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hp, hl⟩ := hi k (Finset.mem_Ico.mp hk).1
    exact ((lt_div_iff₀ hp).mp hl).le
  apply (lt_div_iff₀ hj).mpr
  linear_combination hgap + hlo

/-- Stolz–Cesàro, unbounded denominator case. -/
theorem stolz {g : ℕ → ℝ} {x : ℝ}
    (hg : Tendsto g atTop atTop) (hpos : ∀ᶠ j in atTop, 0 < step g j)
    (h : Tendsto (fun j => step t j / step g j) atTop (𝓝 x)) :
    Tendsto (fun j => t j / g j) atTop (𝓝 x) := by
  refine tendsto_order.mpr ⟨fun _ => stolz_lower hg hpos h, fun y hy => ?_⟩
  have e (i) : step (fun j => -t j) i = -step t i := (neg_sub' _ _).symm
  have hx : Tendsto (fun i => step (fun j => -t j) i / step g i) atTop (𝓝 (-x)) := by
    simp only [e, neg_div]
    exact h.neg
  simpa only [neg_div, neg_lt_neg_iff] using stolz_lower hg hpos hx (neg_lt_neg hy)

/-! ### Geometric growth -/

theorem weight_pos (b : ℝ) (S : ℕ → ℝ) (j : ℕ) : 0 < weight b S j :=
  Real.rpow_pos_of_pos zero_lt_two _

theorem spanD_pos (b : ℝ) (S : ℕ → ℝ) (j : ℕ) : 0 < spanD b S j :=
  Real.rpow_pos_of_pos zero_lt_two _

theorem weight_ratio (b : ℝ) (S : ℕ → ℝ) (j : ℕ) :
    weight b S (j+1) / weight b S j = 2 ^ (-b * step S j) := by
  rw [step, mul_sub]
  exact (Real.rpow_sub zero_lt_two ..).symm

theorem spanD_ratio (b : ℝ) (S : ℕ → ℝ) (j : ℕ) :
    spanD b S (j+1) / spanD b S j = 2 ^ (b * (1 - 2 * step S j) / 3) := by
  unfold spanD step
  rw [← Real.rpow_sub zero_lt_two, ← sub_div, ← mul_sub, Nat.cast_add, Nat.cast_one,
    mul_sub (2:ℝ)]
  rw [sub_sub_sub_comm, add_sub_cancel_left]

namespace Model

theorem step_abs_le_one (h : Model b S) (j : ℕ) : |step S j| ≤ 1 := by
  obtain ⟨a, u, ha, hu, hs⟩ := h.steps
  exact abs_le.mpr ⟨ha.le.trans (hs j).1, (hs j).2.trans (hu.le.trans (by norm_num))⟩

theorem abs_height (h : Model b S) (j : ℕ) : |S j| ≤ j := by
  have h' := bounds_of_step h.zero (fun i => abs_le.mp (h.step_abs_le_one i)) j
  rw [mul_neg_one, mul_one] at h'
  exact abs_le.mpr h'

private theorem exp_abs (h : Model b S) (j : ℕ) : |-b * step S j| ≤ b := by
  rw [abs_mul, abs_neg, abs_of_pos h.pos]
  exact mul_le_of_le_one_right h.pos.le (h.step_abs_le_one j)

theorem weight_succ_lo (h : Model b S) (j : ℕ) :
    2 ^ (-b) * weight b S j ≤ weight b S (j+1) := by
  rw [← le_div_iff₀ (weight_pos ..), weight_ratio]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (abs_le.mp (h.exp_abs j)).1

theorem weight_succ_hi (h : Model b S) (j : ℕ) :
    weight b S (j+1) ≤ 2 ^ b * weight b S j := by
  rw [← div_le_iff₀ (weight_pos ..), weight_ratio]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (abs_le.mp (h.exp_abs j)).2

theorem spanD_geom (h : Model b S) :
    ∃ r, 1 < r ∧ ∀ j, r * spanD b S j ≤ spanD b S (j+1) := by
  obtain ⟨a, u, _, hu, hs⟩ := h.steps
  have hu' : 0 < 1 - 2 * u := sub_pos.mpr ((lt_div_iff₀' zero_lt_two).mp hu)
  have hp : 0 < b * (1 - 2 * u) / 3 := div_pos (mul_pos h.pos hu') (by norm_num)
  refine ⟨_, Real.one_lt_rpow one_lt_two hp, fun j => ?_⟩
  rw [← le_div_iff₀ (spanD_pos ..), spanD_ratio]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) h.pos.le)
      (by norm_num))
  exact mul_le_mul_of_nonneg_left (hs j).2 zero_le_two

theorem spanD_strictMono (h : Model b S) : StrictMono (spanD b S) := by
  obtain ⟨r, hr, hr'⟩ := h.spanD_geom
  exact strictMono_nat_of_lt_succ fun j =>
    (lt_mul_of_one_lt_left (spanD_pos ..) hr).trans_le (hr' j)

theorem spanD_tendsto (h : Model b S) : Tendsto (spanD b S) atTop atTop := by
  obtain ⟨_, hr, hr'⟩ := h.spanD_geom
  exact tendsto_atTop_of_geom_le (spanD_pos ..) hr hr'

theorem weight_div_spanD (h : Model b S) :
    Tendsto (fun j => weight b S j / spanD b S j) atTop (𝓝 0) := by
  obtain ⟨a, u, ha, _, hs⟩ := h.steps
  have ha' : 0 < 1 + a := neg_lt_iff_pos_add'.mp ha
  have hx : Tendsto (fun j => j + S j) atTop atTop :=
    tendsto_atTop_mono (fun j => by
      rw [mul_add, mul_one]
      exact add_le_add_right (bounds_of_step h.zero hs j).1 _)
      (tendsto_natCast_atTop_atTop.atTop_mul_const ha')
  have hz := (hx.const_mul_atTop h.pos).atTop_div_const (by norm_num : (0 : ℝ) < 3)
  have hz' := hz.const_mul_atTop (Real.log_pos one_lt_two)
  refine ((Real.tendsto_exp_atTop.comp hz').inv_tendsto_atTop).congr' ?_
  refine Eventually.of_forall fun j => ?_
  dsimp only [Pi.inv_apply, Function.comp_apply, weight, spanD]
  rw [← Real.rpow_def_of_pos zero_lt_two, ← Real.rpow_neg zero_le_two,
    ← Real.rpow_sub zero_lt_two]
  congr 1
  ring

theorem div_spanD (h : Model b S) (ht : Monotone t)
    (hstep : Tendsto (fun j => step t j / spanD b S j) atTop (𝓝 0)) :
    Tendsto (fun j => t j / spanD b S j) atTop (𝓝 0) := by
  have hp (j : ℕ) : 0 < step (spanD b S) j :=
    sub_pos.mpr (h.spanD_strictMono (Nat.lt_succ_self j))
  have hp' (j : ℕ) : 0 ≤ step t j := sub_nonneg.mpr (ht (Nat.le_succ j))
  apply stolz h.spanD_tendsto (Eventually.of_forall hp)
  obtain ⟨r, hr, hr'⟩ := h.spanD_geom
  have hub := hstep.div_const (r - 1)
  rw [zero_div] at hub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
    (fun j => div_nonneg (hp' j) (hp j).le) (fun j => ?_)
  rw [← div_mul_eq_div_div_swap]
  refine div_le_div_of_nonneg_left (hp' j) (mul_pos (sub_pos.mpr hr) (spanD_pos ..)) ?_
  rw [sub_mul, one_mul]
  exact sub_le_sub_right (hr' j) _

theorem nat_div_spanD (h : Model b S) :
    Tendsto (fun j => j / spanD b S j) atTop (𝓝 0) := by
  apply h.div_spanD Nat.mono_cast
  have e (j : ℕ) : step (fun i => (i : ℝ)) j = 1 := by
    rw [step, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  simp only [e, one_div]
  exact h.spanD_tendsto.inv_tendsto_atTop

end Model

/-! ### Exhausting the solution interval -/

variable {n d : ℕ} {m : Mass (Fin n)} {s : Side} {x : Phase (Fin n) d}
variable {v u w : ℝ}

theorem time_of_mem_interval (hv : s.time v ∈ (m.vf d).times x)
    (hu : s.time u ∈ (m.vf d).times x)
    (hw : w ∈ Icc v u) : s.time w ∈ (m.vf d).times x := by
  have h := (m.vf d).ordConnected_times x
  cases s with
  | future => exact h.out hv hu hw
  | past => exact h.out hu hv ⟨neg_le_neg hw.2, neg_le_neg hw.1⟩

private theorem diam_le (q : Config (Fin n) d) :
    diameter q ≤ ‖q‖ + ‖q‖ := by
  apply Metric.diam_le_of_forall_dist_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact (dist_le_norm_add_norm ..).trans (add_le_add (norm_le_pi_norm ..) (norm_le_pi_norm ..))

private theorem bounded_diam (hv : s.time v ∈ (m.vf d).times x)
    (hu : s.time u ∈ (m.vf d).times x) :
    ∃ c, ∀ w ∈ Icc v u, m.endDiam s x w ≤ c := by
  have hf : ContinuousOn (fun w => ‖((m.vf d).flow (s.time w) x).1‖) (Icc v u) := by
    intro w hw
    have hc := ((m.vf d).hasDerivAt_flow (time_of_mem_interval hv hu hw)).continuousAt
    exact (hc.comp s.continuous_time.continuousAt).fst.norm.continuousWithinAt
  obtain ⟨c, hc⟩ := isCompact_Icc.bddAbove_image hf
  exact ⟨c + c, fun w hw =>
    (diam_le _).trans (add_le_add (hc ⟨w, hw, rfl⟩) (hc ⟨w, hw, rfl⟩))⟩

namespace Reads

variable (h : Reads m s x b S t)
include h

theorem ordinary : x ∈ OAI.MathematicalPhysics.NewtonianGravity.ordinary :=
  (m.vf d).mem_dom (h.times 0)

theorem step_pos (j : ℕ) : 0 < step t j := by
  obtain ⟨_, hc, hlo⟩ := h.lower
  exact (mul_pos hc (weight_pos ..)).trans_le (hlo j)

theorem strictMono : StrictMono t :=
  strictMono_nat_of_lt_succ fun j => sub_pos.mp (h.step_pos j)

theorem cofinal (hu : s.time u ∈ (m.vf d).times x) : ∃ j, u < t j := by
  obtain ⟨c, hc⟩ := bounded_diam (h.times 0) hu
  obtain ⟨C, hC, hD⟩ := h.diam
  obtain ⟨j, hj⟩ := (h.spanD_tendsto.eventually (eventually_gt_atTop (c*C))).exists
  have hd := (hD j (t j) ⟨le_rfl, (h.strictMono (Nat.lt_succ_self j)).le⟩).1
  have hd' := ((lt_div_iff₀ hC).mpr hj).trans_le hd
  exact ⟨j, lt_of_not_ge fun hj => hd'.not_ge
    (hc _ ⟨h.strictMono.monotone (Nat.zero_le j), hj⟩)⟩

private theorem eventually_above (hu : s.time u ∈ (m.vf d).times x) :
    ∀ᶠ j in atTop, u < t j := by
  obtain ⟨j, hj⟩ := h.cofinal hu
  exact (eventually_ge_atTop j).mono fun _ hj' => hj.trans_le (h.strictMono.monotone hj')

theorem cut_lt (hT : (m.vf d).life s x ≠ ⊤) (j : ℕ) :
    t j < ((m.vf d).life s x).toReal := by
  rcases lt_or_ge (t j) 0 with hj | hj
  · exact hj.trans_le ENNReal.toReal_nonneg
  · exact ((m.vf d).time_mem_times_of_finite hT hj).mp (h.times j)

theorem tendsto_finite (hT : (m.vf d).life s x ≠ ⊤) :
    Tendsto t atTop (𝓝 ((m.vf d).life s x).toReal) := by
  refine tendsto_order.mpr ⟨fun u hu => ?_,
    fun _ hu => Eventually.of_forall fun j => (h.cut_lt hT j).trans hu⟩
  have hp := ENNReal.toReal_pos ((m.vf d).life_pos s h.ordinary).ne' hT
  have hm := ((m.vf d).time_mem_times_of_finite hT (le_max_right u 0)).mpr
    (max_lt hu hp)
  exact (h.eventually_above hm).mono fun _ hj => (le_max_left ..).trans_lt hj

theorem tendsto_top (hT : (m.vf d).life s x = ⊤) : Tendsto t atTop atTop := by
  refine tendsto_atTop.2 fun u => ?_
  have hm := ((m.vf d).time_mem_times (x := x) s (le_max_right u 0)).mpr
    (by rw [hT]; exact ENNReal.ofReal_lt_top)
  exact (h.eventually_above hm).mono fun _ hj => (le_max_left ..).trans hj.le

theorem tendsto : Tendsto t atTop ((m.vf d).endFilter s x) := by
  unfold VF.endFilter endFilter
  split
  · exact h.tendsto_top ‹_›
  · exact tendsto_nhdsWithin_iff.mpr
      ⟨h.tendsto_finite ‹_›, Eventually.of_forall (h.cut_lt ‹_›)⟩

theorem eventually_gt_cut (j : ℕ) : ∀ᶠ u in (m.vf d).endFilter s x, t j < u := by
  unfold VF.endFilter endFilter
  split
  · exact eventually_gt_atTop _
  · exact (eventually_gt_nhds (h.cut_lt ‹_› j)).filter_mono nhdsWithin_le_nhds

/-! ### Lifetime -/

theorem summable_step_iff : Summable (step t) ↔ Summable (weight b S) := by
  constructor
  · intro hs
    obtain ⟨c, hc, hc'⟩ := h.lower
    exact Summable.of_nonneg_of_le (fun j => (weight_pos ..).le)
      (fun j => (le_div_iff₀' hc).mpr (hc' j)) (hs.div_const c)
  · intro hs
    obtain ⟨_, _, hup⟩ := h.upper
    exact Summable.of_nonneg_of_le (fun j => (h.step_pos j).le) hup (hs.mul_left _)

theorem finite_iff : (m.vf d).life s x ≠ ⊤ ↔ Summable (weight b S) := by
  rw [← h.summable_step_iff]
  constructor
  · exact fun ht => (hasSum_step h.strictMono.monotone (h.tendsto_finite ht)).summable
  · intro hs ht
    have hu := hs.hasSum.tendsto_sum_nat.add_const (t 0)
    simp only [sum_step, sub_add_cancel] at hu
    exact not_tendsto_atTop_of_tendsto_nhds hu (h.tendsto_top ht)

theorem life_top (hs : ¬Summable (weight b S)) : (m.vf d).life s x = ⊤ :=
  not_ne_iff.mp (h.finite_iff.not.mpr hs)

theorem hasSum (hs : Summable (weight b S)) :
    HasSum (step t) (((m.vf d).life s x).toReal - t 0) :=
  hasSum_step h.strictMono.monotone (h.tendsto_finite (h.finite_iff.mpr hs))

theorem hasSum_tail (hs : Summable (weight b S)) (j : ℕ) :
    HasSum (fun k => step t (j + k)) (((m.vf d).life s x).toReal - t j) :=
  hasSum_step_add h.strictMono.monotone (h.tendsto_finite (h.finite_iff.mpr hs)) j

theorem life_eq (hs : Summable (weight b S)) :
    ((m.vf d).life s x).toReal = t 0 + ∑' j, step t j := by
  rw [(h.hasSum hs).tsum_eq, add_sub_cancel]

end Reads

/-! ### Block index -/

/-- Block containing the time (half-open convention; junk value if none). -/
def idx (t : ℕ → ℝ) (u : ℝ) : ℕ :=
  sSup {j | t j ≤ u}

namespace Reads

variable (h : Reads m s x b S t)
include h

private theorem idx_bdd (hu : s.time u ∈ (m.vf d).times x) :
    BddAbove {j | t j ≤ u} := by
  obtain ⟨k, hk⟩ := h.cofinal hu
  exact ⟨k, fun _ hj => h.strictMono.le_iff_le.mp (le_trans hj hk.le)⟩

theorem idx_mem (hu : s.time u ∈ (m.vf d).times x) (hu' : t 0 ≤ u) :
    u ∈ Ico (t (idx t u)) (t (idx t u + 1)) := by
  have hb := h.idx_bdd hu
  exact ⟨Nat.sSup_mem ⟨0, hu'⟩ hb, lt_of_not_ge fun hge =>
    (Nat.lt_succ_self (idx t u)).not_ge (le_csSup hb hge)⟩

theorem idx_cut (j : ℕ) : idx t (t j) = j :=
  IsGreatest.csSup_eq ⟨le_refl (t j), fun _ => h.strictMono.le_iff_le.mp⟩

theorem block : ∀ᶠ u in (m.vf d).endFilter s x,
    u ∈ Icc (t (idx t u)) (t (idx t u + 1)) := by
  filter_upwards [h.eventually_gt_cut 0, (m.vf d).eventually_time_mem_times s h.ordinary]
    with u hu hu'
  exact Ico_subset_Icc_self (h.idx_mem hu'.2 hu.le)

theorem tendsto_idx : Tendsto (idx t) ((m.vf d).endFilter s x) atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [h.eventually_gt_cut j, (m.vf d).eventually_time_mem_times s h.ordinary]
    with u hu hu'
  exact le_csSup (h.idx_bdd hu'.2) hu.le

theorem map_idx : map (idx t) ((m.vf d).endFilter s x) = atTop := by
  refine le_antisymm h.tendsto_idx ?_
  have hx := map_mono (m := idx t) h.tendsto
  rw [map_map, show idx t ∘ t = id from funext h.idx_cut, map_id] at hx
  exact hx

/-! ### Explosive or superhyperbolic -/

theorem tendsto_diam : Tendsto (m.endDiam s x) ((m.vf d).endFilter s x) atTop := by
  obtain ⟨C, hC, hD⟩ := h.diam
  exact tendsto_atTop_mono' _ (h.block.mono fun _ hu => (hD _ _ hu).1)
    ((h.spanD_tendsto.atTop_div_const hC).comp h.tendsto_idx)

theorem explosive (hs : Summable (weight b S)) : m.Explosive s x :=
  ⟨h.ordinary, h.finite_iff.mpr hs, h.tendsto_diam⟩

private theorem time_div_spanD :
    Tendsto (fun j => t (j+1) / spanD b S j) atTop (𝓝 0) := by
  have hstep : Tendsto (fun j => step t j / spanD b S j) atTop (𝓝 0) := by
    obtain ⟨C, _, hup⟩ := h.upper
    have hhi := h.weight_div_spanD.const_mul C
    simp only [mul_zero, ← mul_div_assoc] at hhi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun j => div_nonneg (h.step_pos j).le (spanD_pos ..).le)
      (fun j => div_le_div_of_nonneg_right (hup j) (spanD_pos ..).le)
  simpa only [← add_div, step, sub_add_cancel, zero_add] using
    hstep.add (h.div_spanD h.strictMono.monotone hstep)

theorem tendsto_diam_div_time :
    Tendsto (fun u => m.endDiam s x u / u) ((m.vf d).endFilter s x) atTop := by
  obtain ⟨C, hC, hD⟩ := h.diam
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨a, hra, ha⟩ : ∃ a, r ≤ a ∧ 0 < a := ⟨_, le_max_left r 1, lt_max_of_lt_right zero_lt_one⟩
  have hlim := h.time_div_spanD.const_mul a
  simp only [mul_zero, ← mul_div_assoc] at hlim
  filter_upwards [h.block, (m.vf d).eventually_time_mem_times s h.ordinary,
    h.tendsto_idx.eventually (hlim.eventually (eventually_lt_nhds (one_div_pos.mpr hC)))]
    with u hu hu' hlt
  refine hra.trans ((le_div_iff₀ hu'.1).mpr ?_)
  have hi := (div_lt_div_iff₀ (spanD_pos ..) hC).mp hlt
  rw [one_mul, ← lt_div_iff₀ hC] at hi
  exact (mul_le_mul_of_nonneg_left hu.2 ha.le).trans (hi.le.trans (hD _ _ hu).1)

theorem super (hs : ¬Summable (weight b S)) : m.Super s x := by
  have ht := h.life_top hs
  refine ⟨h.ordinary, ht, ?_⟩
  have he : (m.vf d).endFilter s x = atTop := ite_eq_left ht
  simpa only [he, Mass.endDiam] using h.tendsto_diam_div_time

end Reads

/-! ### Lifetime estimates -/

theorem summable_shift {f : ℕ → ℝ} (hf : Summable f) (j : ℕ) :
    Summable (fun k => f (j + k)) :=
  hf.comp_injective (i := (j + ·)) (add_right_injective j)

namespace Reads

variable (h : Reads m s x b S t) (hs : Summable (weight b S))
include h hs

theorem tail_lower {c : ℝ} (hlo : ∀ j, c * weight b S j ≤ step t j) (j : ℕ) :
    c * ∑' k, weight b S (j + k) ≤ ((m.vf d).life s x).toReal - t j :=
  hasSum_le (fun _ => hlo _) ((summable_shift hs j).hasSum.mul_left c) (h.hasSum_tail hs j)

theorem tail_upper :
    ∃ C, 0 < C ∧ ∀ j, ((m.vf d).life s x).toReal - t j ≤ C * ∑' k, weight b S (j + k) := by
  obtain ⟨C, hC, hup⟩ := h.upper
  exact ⟨C, hC, fun j => hasSum_le (fun _ => hup _) (h.hasSum_tail hs j)
    ((summable_shift hs j).hasSum.mul_left C)⟩

theorem tail_weight :
    ∃ c, 0 < c ∧ ∀ j, c * weight b S j ≤ ((m.vf d).life s x).toReal - t (j+1) := by
  obtain ⟨c, hc, hlo⟩ := h.lower
  refine ⟨c * 2 ^ (-b), mul_pos hc (Real.rpow_pos_of_pos zero_lt_two _), fun j => ?_⟩
  rw [mul_assoc]
  exact ((mul_le_mul_of_nonneg_left (h.weight_succ_lo j) hc.le).trans (hlo (j+1))).trans
    (sub_le_sub_right (h.cut_lt (h.finite_iff.mpr hs) _).le _)

/-- Even if an observer stops at an arbitrary diameter smaller than the
index, that observer has not passed the block. -/
theorem before_block :
    ∀ᶠ j : ℕ in atTop, ∀ u ∈ Ico 0 ((m.vf d).life s x).toReal,
      m.endDiam s x u < j → u ≤ t j := by
  obtain ⟨C, hC, hD⟩ := h.diam
  filter_upwards [h.nat_div_spanD.eventually (eventually_lt_nhds (one_div_pos.mpr hC))]
    with j hj u hu hlt
  refine le_of_not_gt fun hge => ?_
  have hT := h.finite_iff.mpr hs
  have hm := ((m.vf d).time_mem_times_of_finite hT hu.1).mpr hu.2
  have hjk : j ≤ idx t u := le_csSup (h.idx_bdd hm) hge.le
  have hd := (hD _ _ (Ico_subset_Icc_self (h.idx_mem hm
    ((h.strictMono.monotone (Nat.zero_le _)).trans hge.le)))).1
  rw [div_lt_div_iff₀ (spanD_pos ..) hC, one_mul, ← lt_div_iff₀ hC] at hj
  exact (hd.trans_lt hlt).not_ge (hj.le.trans
    (div_le_div_of_nonneg_right (h.spanD_strictMono.monotone hjk) hC.le))

omit hs in
theorem after_block :
    ∃ M : ℕ, 1 < M ∧ ∀ j u, t 0 ≤ u → (M : ℝ)^j < m.endDiam s x u → t j ≤ u := by
  obtain ⟨C, _, hD⟩ := h.diam
  obtain ⟨M, hM⟩ := exists_nat_gt (max C (2 ^ b))
  have hC := (le_max_left ..).trans hM.le
  have hb := (le_max_right ..).trans hM.le
  have h1 := (Real.one_lt_rpow one_lt_two h.pos).trans_le hb
  refine ⟨M, by exact_mod_cast h1, fun j u hu => ?_⟩
  induction j with
  | zero => exact fun _ => hu
  | succ j ih =>
    intro hlt
    have hj := ih ((pow_le_pow_right₀ h1.le (Nat.le_succ j)).trans_lt hlt)
    refine le_of_not_gt fun hj' => hlt.not_ge ((hD j u ⟨hj, hj'.le⟩).2.trans ?_)
    rw [pow_succ']
    refine mul_le_mul hC (le_trans ?_ (pow_le_pow_left₀ (by positivity) hb _))
      (spanD_pos ..).le (Nat.cast_nonneg _)
    rw [← Real.rpow_mul_natCast zero_le_two]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h.pos.le
    linear_combination 2 * (abs_le.mp (h.abs_height j)).1 / 3

end Reads

theorem Anchored.delay {c : ℝ} (h : Anchored m s x b S c)
    (hs : Summable (weight b S)) :
    c * ∑' j, weight b S j ≤ ((m.vf d).life s x).toReal := by
  obtain ⟨t, hr, h0, hlo⟩ := h
  have htail := hasSum_le hlo (hs.hasSum.mul_left c) (hr.hasSum hs)
  exact htail.trans (sub_le_self _ h0)

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates

/-!
## Reading growth powers from heights

Paper I (long-run schedules); Paper IV (including the withdrawal schedule).
Suppose a clock reads the height sequence `S`. Here we compute both lower
and upper powers:

* For explosive escape, if the weights are summable to every positive power,
  use the **tail infimum** of `S`.
* For superhyperbolic escape, we treat the case of nonincreasing heights.

Working with *reciprocal* powers gives a bounded sequence even when some
powers are infinite. We approximate the reciprocal power by the reciprocal
model power at block index `j`, up to `o(1)`, and transfer liminf/limsup by
`map_idx`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter Set Real
open scoped Topology ENNReal

/-! ### Reciprocal limits -/

theorem continuous_recip : Continuous recip :=
  continuous_coe_ennreal_ereal.comp (continuous_inv.comp ENNReal.continuous_ofReal)

theorem antitone_recip : Antitone recip :=
  fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h))

theorem recip_of_pos {a : ℝ} (ha : 0 < a) : recip a = (↑(a⁻¹) : EReal) := by
  rw [recip, ← ENNReal.ofReal_inv_of_pos ha, EReal.coe_ennreal_ofReal,
    max_eq_left (inv_pos.mpr ha).le]

theorem recip_zero : recip 0 = ⊤ := by simp [recip]

private theorem squeeze_recip {x : ℝ} {y : EReal}
    (h : ∀ ε : ℝ, 0 < ε → recip (x + ε) ≤ y ∧ y ≤ recip (x + -ε)) :
    y = recip x := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hp := ht.const_add x
  have hn := ht.neg.const_add x
  rw [add_zero] at hp
  rw [neg_zero, add_zero] at hn
  have he := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).mono h
  exact le_antisymm
    (ge_of_tendsto (continuous_recip.continuousAt.tendsto.comp hn) (eventually_and.mp he).2)
    (le_of_tendsto (continuous_recip.continuousAt.tendsto.comp hp) (eventually_and.mp he).1)

private theorem reciprocal_pair {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → EReal} {g : α → ℝ}
    (hlo : l.IsBoundedUnder (· ≥ ·) g) (hup : l.IsBoundedUnder (· ≤ ·) g)
    (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in l, recip (g a + ε) ≤ f a ∧ f a ≤ recip (g a + -ε)) :
    liminf f l = recip (limsup g l) ∧ limsup f l = recip (liminf g l) := by
  let F (ε x : ℝ) := recip (x + ε)
  have hm (ε) : Antitone (F ε) := fun _ _ h => antitone_recip (add_le_add_left h _)
  have hc (ε) : Continuous (F ε) := continuous_recip.comp (continuous_id'.add continuous_const)
  constructor
  · have eq (ε) : recip (limsup g l + ε) = liminf (F ε ∘ g) l :=
      (hm ε).map_limsup_of_continuousAt g (hc ε).continuousAt hup hlo.isCoboundedUnder_le
    refine squeeze_recip fun ε hε => ?_
    obtain ⟨h1, h2⟩ := eventually_and.mp (h ε hε)
    rw [eq, eq]
    exact ⟨liminf_le_liminf h1, liminf_le_liminf h2⟩
  · have eq (ε) : recip (liminf g l + ε) = limsup (F ε ∘ g) l :=
      (hm ε).map_liminf_of_continuousAt g (hc ε).continuousAt hup.isCoboundedUnder_ge hlo
    refine squeeze_recip fun ε hε => ?_
    obtain ⟨h1, h2⟩ := eventually_and.mp (h ε hε)
    rw [eq, eq]
    exact ⟨limsup_le_limsup h1, limsup_le_limsup h2⟩

private theorem ratio_close {r D Y X N L M C ε : ℝ}
    (hε : 0 < ε) (hY : 0 < Y)
    (hD : N ≤ D) (hr : |r| ≤ M)
    (hd : |Y - D| ≤ L)
    (hx : |X - r * D| ≤ ε/2 * N + C)
    (hlarge : ε/2 * L + C + M * L ≤ ε/2 * Y) :
    |X / Y - r| ≤ ε := by
  rw [div_sub' hY.ne', abs_div, abs_of_pos hY, div_le_iff₀ hY]
  have hp : 0 ≤ ε/2 := (half_pos hε).le
  have hd' : D ≤ Y + L := by
    rw [← sub_le_iff_le_add']
    exact (abs_le.mp ((abs_sub_comm ..).trans_le hd)).2
  calc
    |X - Y * r| = |(X - r * D) - r * (Y - D)| := by
      rw [mul_sub, sub_sub_sub_cancel_right, mul_comm Y]
    _ ≤ ε/2 * (Y + L) + C + M * L := (abs_sub ..).trans (add_le_add
      (hx.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hD.trans hd') hp) C))
      ((abs_mul ..).trans_le (mul_le_mul hr hd (abs_nonneg _) ((abs_nonneg _).trans hr))))
    _ ≤ _ := by linear_combination hlarge

private theorem bound_recip {r Y X ε : ℝ}
    (hx : 0 < X) (hy : 0 < Y) (h : |X / Y - r| ≤ ε) :
    recip (r + ε) ≤ (↑(Y / X) : EReal) ∧ (↑(Y / X) : EReal) ≤ recip (r + -ε) := by
  rw [← inv_div, ← recip_of_pos (div_pos hx hy)]
  exact ⟨antitone_recip (sub_le_iff_le_add'.mp (abs_le.mp h).2),
    antitone_recip (le_sub_iff_add_le'.mp (abs_le.mp h).1)⟩

/-! ### The model ratio -/

variable {b : ℝ} {S H t : ℕ → ℝ}

/-- Diameter exponent without the block factor. -/
def base (S : ℕ → ℝ) (j : ℕ) : ℝ :=
  j - 2 * S j

/-- Model reciprocal power. -/
def ratio (S H : ℕ → ℝ) (j : ℕ) : ℝ :=
  3 * H j / base S j

/-- Block factor in natural logs. -/
def pitch (b : ℝ) : ℝ := b * log 2

theorem pitch_pos (hb : 0 < b) : 0 < pitch b :=
  mul_pos hb (log_pos one_lt_two)

theorem log_weight (b : ℝ) (S : ℕ → ℝ) (j : ℕ) : log (weight b S j) = - (pitch b * S j) := by
  rw [weight, log_rpow zero_lt_two, neg_mul, neg_mul, mul_right_comm]
  rfl

theorem log_spanD (b : ℝ) (S : ℕ → ℝ) (j : ℕ) :
    log (spanD b S j) = pitch b / 3 * base S j := by
  rw [spanD, log_rpow zero_lt_two, div_mul_eq_mul_div, mul_right_comm,
    pitch, div_mul_eq_mul_div, base]

namespace Model

theorem base_lower (h : Model b S) :
    ∃ k : ℝ, 0 < k ∧ ∀ j, k * j ≤ base S j := by
  obtain ⟨a, u, _, hu, hs⟩ := h.steps
  refine ⟨_, sub_pos.mpr ((lt_div_iff₀' zero_lt_two).mp hu), fun j => ?_⟩
  rw [sub_mul, one_mul, mul_assoc, mul_comm u]
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_left (bounds_of_step h.zero hs j).2 zero_le_two) _

theorem base_pos (h : Model b S) {j : ℕ} (hj : 0 < j) : 0 < base S j := by
  obtain ⟨_, hk, hk'⟩ := h.base_lower
  exact (mul_pos hk (Nat.cast_pos.mpr hj)).trans_le (hk' j)

theorem ratio_mul (h : Model b S) (H : ℕ → ℝ) {j : ℕ} (hj : 0 < j) :
    ratio S H j * log (spanD b S j) = pitch b * H j := by
  rw [ratio, log_spanD, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (h.base_pos hj).ne']
  ring

theorem log_spanD_lower (h : Model b S) :
    ∃ k : ℝ, 0 < k ∧ ∀ j, k * j ≤ log (spanD b S j) := by
  obtain ⟨k, hk, hk'⟩ := h.base_lower
  have hp : 0 < pitch b / 3 := div_pos (pitch_pos h.pos) (by norm_num)
  refine ⟨_, mul_pos hp hk, fun j => ?_⟩
  rw [log_spanD, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk' j) hp.le

theorem ratio_bounded (h : Model b S) (hH : ∀ᶠ j in atTop, |H j| ≤ j) :
    ∃ M, ∀ᶠ j in atTop, |ratio S H j| ≤ M := by
  obtain ⟨k, hk, hk'⟩ := h.base_lower
  refine ⟨3 / k, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hH] with j hj hj'
  have hb := h.base_pos hj
  have hc : 0 < (3 : ℝ) := by norm_num
  rw [ratio, abs_div, abs_mul, abs_of_pos hc, abs_of_pos hb, div_le_div_iff₀ hb hk,
    mul_assoc, mul_comm |H j|]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hj' hk.le).trans (hk' j)) hc.le

end Model

private theorem log_gap {x y C : ℝ} (hx : 0 < x) (hc : 0 < C)
    (hy : y ∈ Icc (x / C) (C * x)) :
    |log y - log x| ≤ log C := by
  have hlo := div_pos hx hc
  have h1 := log_le_log hlo hy.1
  have h2 := log_le_log (hlo.trans_le hy.1) hy.2
  rw [log_div hx.ne' hc.ne'] at h1
  rw [log_mul hc.ne' hx.ne'] at h2
  exact abs_le.mpr
    ⟨(le_sub_iff_add_le').mpr h1, sub_le_iff_le_add.mpr h2⟩

variable {n d : ℕ} {m : Mass (Fin n)} {s : Side} {x : Phase (Fin n) d}

theorem Reads.log_close (h : Reads m s x b S t) :
    ∃ L, ∀ᶠ u in (m.vf d).endFilter s x,
      |log (m.endDiam s x u) - log (spanD b S (idx t u))| ≤ L := by
  obtain ⟨C, hC, hD⟩ := h.diam
  exact ⟨log C, h.block.mono fun u hu => log_gap (spanD_pos ..) hC (hD _ u hu)⟩

/-- Criterion: the log time scale agrees with the one predicted from `H`,
up to sublinear error in the block index. -/
theorem Reads.power_pair (h : Reads m s x b S t) (hH : ∀ᶠ j in atTop, |H j| ≤ j)
    (hx : ∀ ε : ℝ, 0 < ε → ∃ C, ∀ᶠ u in (m.vf d).endFilter s x,
      |log (m.endScale s x u) - pitch b * H (idx t u)| ≤ ε * idx t u + C) :
    PowerPair m s x (ratio S H) := by
  let l := (m.vf d).endFilter s x
  let g := ratio S H ∘ idx t
  have : l.NeBot := by
    unfold l VF.endFilter endFilter
    split <;> infer_instance
  obtain ⟨k, hk, hk'⟩ := h.log_spanD_lower
  obtain ⟨L, hd⟩ := h.log_close
  obtain ⟨M, hm⟩ := h.ratio_bounded hH
  have hg : ∀ᶠ u in l, |g u| ≤ M := h.tendsto_idx.eventually hm
  have hlo : l.IsBoundedUnder (· ≥ ·) g := ⟨-M, hg.mono fun _ hu => (abs_le.mp hu).1⟩
  have hup : l.IsBoundedUnder (· ≤ ·) g := ⟨M, hg.mono fun _ hu => (abs_le.mp hu).2⟩
  rw [PowerPair, ← h.map_idx, ← limsup_comp, ← liminf_comp]
  unfold Mass.lowerPower Mass.upperPower
  refine reciprocal_pair hlo hup fun ε hε => ?_
  have hp := half_pos hε
  obtain ⟨C, hC⟩ := hx _ (mul_pos hp hk)
  have hy := tendsto_log_atTop.comp h.tendsto_diam
  filter_upwards [hd, hg, hC, h.tendsto_idx.eventually (eventually_gt_atTop 0),
    hy.eventually (eventually_gt_atTop 0),
    (m.endScale_tendsto s x).eventually (eventually_gt_atTop 1),
    (hy.const_mul_atTop hp).eventually (eventually_ge_atTop (ε/2 * L + C + M * L))]
    with u hd hg hC hj hu hxu hlarge
  rw [← h.ratio_mul H hj, mul_assoc] at hC
  exact bound_recip (log_pos hxu) hu (ratio_close hε hu (hk' _) hg hd hC hlarge)

/-! ### Explosive case with heights tending sufficiently fast to +∞ -/

/-- Summability of all positive powers of weights. -/
def Rapid (S : ℕ → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → Summable (fun j => exp (-p * S j))

/-- Future minimum height (in applications the infimum is attained). -/
def tailInf (S : ℕ → ℝ) (j : ℕ) : ℝ :=
  ⨅ k, S (j + k)

theorem weight_eq_exp (b : ℝ) (S : ℕ → ℝ) (j : ℕ) :
    weight b S j = exp (-pitch b * S j) := by
  rw [neg_mul, ← log_weight, exp_log (weight_pos ..)]

namespace Rapid

theorem summable (hs : Rapid S) (hb : 0 < b) : Summable (weight b S) := by
  rw [show weight b S = _ from funext (weight_eq_exp b S)]
  exact hs _ (pitch_pos hb)

theorem tendsto (hs : Rapid S) : Tendsto S atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  have ht := (hs 1 zero_lt_one).tendsto_atTop_zero
  refine (ht.eventually (eventually_lt_nhds (exp_pos (-a)))).mono fun i hi => ?_
  rw [exp_lt_exp, neg_one_mul, neg_lt_neg_iff] at hi
  exact hi.le

theorem tailInf_min (hs : Rapid S) (j : ℕ) :
    (∀ k, tailInf S j ≤ S (j + k)) ∧ ∃ k, tailInf S j = S (j + k) := by
  have ht : Tendsto (fun k => S (j + k)) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    exact hs.tendsto.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k j) tendsto_id)
  obtain ⟨k, hk⟩ := ht.exists_forall_le
  have hb : BddBelow (range (fun k => S (j + k))) :=
    ⟨_, forall_mem_range.mpr hk⟩
  exact ⟨ciInf_le hb, k, le_antisymm (ciInf_le hb k) (le_ciInf hk)⟩

theorem tailInf_bound (hs : Rapid S) (h : Model b S) :
    ∀ᶠ j in atTop, |tailInf S j| ≤ j := by
  obtain ⟨i, hi⟩ := eventually_atTop.mp (hs.tendsto.eventually (eventually_ge_atTop 0))
  filter_upwards [eventually_ge_atTop i] with j hj
  have h0 : 0 ≤ tailInf S j :=
    le_ciInf (fun k => hi _ (hj.trans (Nat.le_add_right _ _)))
  rw [abs_of_nonneg h0]
  exact ((hs.tailInf_min j).1 0).trans (abs_le.mp (h.abs_height j)).2

/-- The largest remaining weight controls the entire tail to within
an arbitrarily small loss in the exponent. -/
theorem tail_le (hs : Rapid S) (h : Model b S) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ j, ∑' k, weight b S (j + k) ≤
      C * exp (ε * j) * exp (- (pitch b * tailInf S j)) := by
  let p := min ε (pitch b)
  have hp := lt_min hε (pitch_pos h.pos)
  have hsm := hs p hp
  refine ⟨_, hsm.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _), fun j => ?_⟩
  rw [mul_assoc, ← tsum_mul_right]
  refine Summable.tsum_le_tsum_of_inj (j + ·) (add_right_injective j)
    (fun _ _ => mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (exp_pos _).le))
    (fun k => ?_) (summable_shift (hs.summable h.pos) j) (hsm.mul_right _)
  rw [weight_eq_exp, ← exp_add, ← exp_add, exp_le_exp]
  have hle := (hs.tailInf_min j).1
  have hle' := (hle 0).trans (abs_le.mp (h.abs_height j)).2
  have h1 : p * tailInf S j ≤ ε * j := (mul_le_mul_of_nonneg_left hle' hp.le).trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left (hle k)
    (sub_nonneg.mpr (show p ≤ pitch b from min_le_right ..))
  linear_combination h1 + h2

end Rapid

private theorem log_estimate {c C e u y : ℝ} (hc : 0 < c) (hC : 0 < C)
    (he : 0 ≤ e) (hlo : c * exp y ≤ u) (hup : u ≤ C * exp e * exp y) :
    |log u - y| ≤ e + max (-log c) (log C) := by
  have hp := mul_pos hc (exp_pos y)
  have h1 := log_le_log hp hlo
  have h2 := log_le_log (hp.trans_le hlo) hup
  rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at h1
  rw [log_mul (mul_pos hC (exp_pos _)).ne' (exp_pos _).ne',
    log_mul hC.ne' (exp_pos _).ne', log_exp, log_exp] at h2
  have hm := (le_max_left (-log c) (log C)).trans (le_add_of_nonneg_left he)
  refine abs_le.mpr ⟨(neg_le.mp hm).trans (le_sub_iff_add_le.mpr h1),
    (sub_le_iff_le_add.mpr h2).trans ?_⟩
  rw [add_comm (log C)]
  exact add_le_add_right (le_max_right ..) _

theorem Reads.powers_exp (h : Reads m s x b S t) (hs : Rapid S) :
    m.Explosive s x ∧ PowerPair m s x (ratio S (tailInf S)) := by
  have hw := hs.summable h.pos
  refine ⟨h.explosive hw, h.power_pair (hs.tailInf_bound h.toModel) (fun ε hε => ?_)⟩
  obtain ⟨B, hB, htail⟩ := hs.tail_le h.toModel hε
  obtain ⟨C, hC, hup⟩ := h.tail_upper hw
  obtain ⟨c, hc, hlo⟩ := h.tail_weight hw
  refine ⟨max (-log c) (log (C * B)), ?_⟩
  filter_upwards [h.block] with u hu
  set j := idx t u
  rw [Mass.endScale, ite_eq_right (h.finite_iff.mpr hw), log_inv, ← abs_neg, neg_sub', neg_neg]
  refine log_estimate hc (mul_pos hC hB) (mul_nonneg hε.le (Nat.cast_nonneg _)) ?_ ?_
  · obtain ⟨k, hk⟩ := (hs.tailInf_min j).2
    rw [hk, ← neg_mul, ← weight_eq_exp]
    have hj := Nat.succ_le_succ (Nat.le_add_right j k)
    exact (hlo _).trans (sub_le_sub_left (hu.2.trans (h.strictMono.monotone hj)) _)
  · rw [mul_assoc (C * B), mul_assoc C, ← mul_assoc B]
    exact ((sub_le_sub_left hu.1 _).trans (hup j)).trans
      (mul_le_mul_of_nonneg_left (htail j) hC.le)

/-! ### Complete case with nonincreasing height -/

theorem Model.weight_mono (h : Model b S) (hS : Antitone S) :
    Monotone (weight b S) :=
  fun _ _ hij => Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonpos_left (hS hij) (neg_nonpos.mpr h.pos.le))

theorem Model.one_le_weight (h : Model b S) (hS : Antitone S) (j : ℕ) :
    1 ≤ weight b S j := by
  refine le_trans ?_ (h.weight_mono hS (Nat.zero_le j))
  rw [weight, h.zero, mul_zero, Real.rpow_zero]

theorem Model.not_summable (h : Model b S) (hS : Antitone S) :
    ¬Summable (weight b S) := by
  intro hs
  obtain ⟨j, hj⟩ := (hs.tendsto_atTop_zero.eventually (eventually_lt_nhds zero_lt_one)).exists
  exact hj.not_ge (h.one_le_weight hS j)

/-- Elapsed time dominates a constant times the latest weight. -/
theorem Reads.time_lower (h : Reads m s x b S t) (ht : (m.vf d).life s x = ⊤) :
    ∃ c, 0 < c ∧ ∀ᶠ j in atTop, c * weight b S j ≤ t j := by
  obtain ⟨c, hc, hlo⟩ := h.lower
  have hp := Real.rpow_pos_of_pos zero_lt_two b
  obtain ⟨i, hi⟩ := eventually_atTop.mp
    ((h.tendsto_top ht).eventually (eventually_ge_atTop 0))
  refine ⟨_, div_pos hc hp, eventually_atTop.mpr ⟨i+1, ?_⟩⟩
  rintro (_|j) hj
  · exact (Nat.not_succ_le_zero _ hj).elim
  rw [div_mul_eq_mul_div, mul_div_assoc]
  have hstep : step t j ≤ t (j+1) := sub_le_self _ (hi _ (Nat.le_of_succ_le_succ hj))
  exact (mul_le_mul_of_nonneg_left
    ((div_le_iff₀' hp).mpr (h.weight_succ_hi j)) hc.le).trans ((hlo j).trans hstep)

/-- Bound elapsed time up to constants by cumulative weight. -/
theorem Reads.time_upper (h : Reads m s x b S t) :
    ∃ C, 0 < C ∧ ∀ j, t (j+1) ≤ C * ∑ i ∈ Finset.range (j+1), weight b S i := by
  obtain ⟨C, hC, hup⟩ := h.upper
  refine ⟨_, add_pos_of_pos_of_nonneg hC (abs_nonneg (t 0)), fun j => ?_⟩
  have hp : 1 ≤ ∑ i ∈ Finset.range (j+1), weight b S i := by
    have he : weight b S 0 = 1 := by rw [weight, h.zero, mul_zero, Real.rpow_zero]
    exact he.symm.trans_le (Finset.single_le_sum (fun i _ => (weight_pos b S i).le)
      (Finset.mem_range.mpr (Nat.succ_pos j)))
  rw [add_mul, Finset.mul_sum]
  refine (sub_le_iff_le_add.mp ?_).trans
    (add_le_add le_rfl ((le_abs_self (t 0)).trans (le_mul_of_one_le_right (abs_nonneg _) hp)))
  rw [← sum_step]
  exact Finset.sum_le_sum fun i _ => hup i

private theorem Model.sum_le (h : Model b S) (hS : Antitone S) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ j, ∑ i ∈ Finset.range (j+1), weight b S i ≤
      B * exp (ε * j) * weight b S j := by
  refine ⟨_, div_pos (exp_pos ε) hε, fun j => ?_⟩
  calc
    _ ≤ ∑ _i ∈ Finset.range (j+1), weight b S j :=
      Finset.sum_le_sum fun i hi => h.weight_mono hS (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (weight_pos ..).le
      rw [Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, ← exp_add, le_div_iff₀' hε,
        mul_add, mul_one, add_comm]
      exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem Reads.powers_super (h : Reads m s x b S t) (hS : Antitone S) :
    m.Super s x ∧ PowerPair m s x (ratio S (-S)) := by
  have hw := h.not_summable hS
  have hb : ∀ᶠ j in atTop, |(-S) j| ≤ j := by
    simpa only [Pi.neg_apply, abs_neg] using Eventually.of_forall h.abs_height
  refine ⟨h.super hw, h.power_pair hb (fun ε hε => ?_)⟩
  have ht := h.life_top hw
  obtain ⟨B, hB, hsum⟩ := h.sum_le hS hε
  obtain ⟨C, hC, hup⟩ := h.time_upper
  obtain ⟨c, hc, hlo⟩ := h.time_lower ht
  refine ⟨max (-log c) (log (C * B)), ?_⟩
  filter_upwards [h.block, h.tendsto_idx.eventually hlo] with u hu hlo
  set j := idx t u
  rw [Mass.endScale, ite_eq_left ht, Pi.neg_apply, mul_neg, ← neg_mul]
  refine log_estimate hc (mul_pos hC hB) (mul_nonneg hε.le (Nat.cast_nonneg _)) ?_ ?_
  · rw [← weight_eq_exp]
    exact hlo.trans hu.1
  · rw [← weight_eq_exp, mul_assoc (C * B), mul_assoc C, ← mul_assoc B]
    exact hu.2.trans ((hup j).trans (mul_le_mul_of_nonneg_left (hsum j) hC.le))

/-! ### Explosive with subexponential tail: both powers infinite -/

theorem weight_one (S : ℕ → ℝ) : weight 1 S = fun j => (2 : ℝ) ^ (-S j) := by
  funext j
  rw [weight, neg_one_mul]

theorem Reads.powers_top (h : Reads m s x b S t) (hs : Summable (weight b S))
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, exp (-ε * j) ≤ ∑' k, weight b S (j+k)) :
    m.lowerPower s x = ⊤ ∧ m.upperPower s x = ⊤ := by
  suffices PowerPair m s x (ratio S (fun _ => 0)) by
    rw [show ratio S (fun _ => 0) = fun _ => 0 by ext; simp [ratio],
      PowerPair, limsup_const, liminf_const, recip_zero] at this
    exact this
  refine h.power_pair (Eventually.of_forall fun j => by simp)
    (fun ε hε => ?_)
  obtain ⟨c, hc, hlo⟩ := h.lower
  refine ⟨ε - log c, ?_⟩
  filter_upwards [h.block, (m.endScale_tendsto s x).eventually (eventually_ge_atTop 1),
    ((tendsto_add_atTop_nat 1).comp h.tendsto_idx).eventually (ht ε hε)]
    with u hu hx hj
  rw [mul_zero, sub_zero, abs_of_nonneg (log_nonneg hx), Mass.endScale,
    ite_eq_right (h.finite_iff.mpr hs), log_inv]
  have he := log_le_log (mul_pos hc (exp_pos _)) ((mul_le_mul_of_nonneg_left hj hc.le).trans
    ((h.tail_lower hs hlo _).trans (sub_le_sub_left hu.2 _)))
  dsimp only [Function.comp_apply] at he
  rw [log_mul hc.ne' (exp_pos _).ne', log_exp, Nat.cast_add, Nat.cast_one] at he
  linear_combination he

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates
