module

public import OAI.NumberTheory.Langlands.Score.PairLayer
public import OAI.NumberTheory.Langlands.PrismStrip
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local tilt: layer estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick

open Filter MeasureTheory Set
open scoped Topology

/-- Darboux squeeze with an o(1) error separately on each test interval. -/
theorem layer_lim (f : ℝ → ℝ) (hf : Antitone f) (g : ℕ → ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (t-s) * f t - ε ≤ g i t - g i s ∧ g i t - g i s ≤ (t-s) * f s + ε) :
    Tendsto (fun i => g i b - g i a) atTop (𝓝 (∫ t in a..b, f t)) := by
  have bound (n : ℕ) (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
      (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop,
      |g i t - g i s - ∫ x in s..t, f x| ≤ (t-s) * (f s - f t) / 2^n + ε := by
    induction n generalizing s t ε with
    | zero =>
      have hb (c : ℝ) : IntervalIntegrable (fun _ => c) volume s t := intervalIntegrable_const
      have hf' : IntervalIntegrable f volume s t := hf.intervalIntegrable
      have L := intervalIntegral.integral_mono_on hst (hb (f t)) hf' (fun _ hx => hf hx.2)
      have U := intervalIntegral.integral_mono_on hst hf' (hb (f s)) (fun _ hx => hf hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at L U
      filter_upwards [h s t hs hst ht ε he] with i ⟨l,u⟩
      rw [abs_le, pow_zero, div_one]
      constructor <;> linarith only [l,u,L,U]
    | succ n ih =>
      let m := (s+t)/2
      have sm : s ≤ m := by dsimp [m]; linarith
      have mt : m ≤ t := by dsimp [m]; linarith
      filter_upwards [ih _ _ hs sm (mt.trans ht) _ (half_pos he),
        ih _ _ (hs.trans sm) mt ht _ (half_pos he)] with i l u
      have j := (abs_add_le ..).trans (add_le_add l u)
      rw [sub_add_sub_comm, intervalIntegral.integral_add_adjacent_intervals
        hf.intervalIntegrable hf.intervalIntegrable] at j
      rw [add_comm (g i m - _), sub_add_sub_cancel] at j
      apply j.trans
      dsimp [m]
      rw [pow_succ]
      exact le_of_eq (by ring)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn⟩ := (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) (a := (b-a) * (f a - f b))).eventually
    (gt_mem_nhds (half_pos he)) |>.exists
  filter_upwards [bound n a b le_rfl hab le_rfl _ (half_pos he)] with i hi
  rw [Real.dist_eq]
  exact hi.trans_lt (by linarith)

variable {L : Type*} [CompleteLattice L] [Ranked L]
  {F : Score L} {a b : ℝ}

theorem pair_layer [CutOK L] (h : F.InRange a b) (ha : a ≤ 0) (hb : 0 ≤ b) (Y : L) :
    F.pair (.ind Y) = a * rk Y + ∫ t in a..b, rk (Y ⊓ F.ge t) := by
  let f t := rk (Y ⊓ F.ge t)
  let g := fun _ : ℝ => rk Y
  have e (t : ℝ) : f t - (if t ≤ 0 then rk Y else 0) =
      (Ioc a b).indicator f t - (Ioc a 0).indicator g t := by
    rcases le_or_gt t a with k|k
    · have lt : F.ge t = ⊤ := top_unique (((F.ge_eq_top _).mpr h.1).ge.trans (F.ge_antitone k))
      simp [indicator, f, k.not_gt, k.trans ha, lt]
    rcases le_or_gt t b with l|l
    · simp [indicator, g, k, l]
    · have lt : F.ge t = ⊥ :=
        bot_unique ((F.ge_le_gt l).trans ((F.gt_eq_bot _).mpr h.2).le)
      simp [indicator, f, l.not_ge, (hb.trans_lt l).not_ge, lt]
  have bd : F.Bounded := ⟨_,_,h⟩
  have i : Antitone f := fun _ _ k => rk_mono (inf_le_inf le_rfl (F.ge_antitone k))
  rw [(Score.pair_ind_by_layer bd.l2.l1 Y).2]
  change (∫ t, f t - (if t ≤ 0 then rk Y else 0)) = _ + ∫ t in a..b, f t
  simp_rw [e]
  rw [integral_sub, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le (ha.trans hb),
    intervalIntegral.integral_const, smul_eq_mul]
  · ring
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr i.intervalIntegrable.1
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr intervalIntegrable_const.1

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
  {o x : X} {R : Prism L o} {s t : ℝ}

theorem layer_band [RankCC X] (hx : R.Sends F x) (hl : shift o a ≤ x)
    (hs : a ≤ s) (hst : s ≤ t) (Y : L) :
    let d := rk (R.strip a t Y ⊓ x) - rk (R.strip a s Y ⊓ x)
    (t-s) * rk (Y ⊓ F.ge t) ≤ d ∧
    d ≤ rk (R.strip s t Y ⊓ R.strip s t (F.ge s)) - rk (shift o s) := by
  have e : (R.strip a t Y ⊓ x) ⊓ shift o s = R.strip a s Y ⊓ x := by
    rw [inf_right_comm, R.inf_strip_right hs hst]
  dsimp only
  rw [← e, ← gap, gap_eq]
  constructor
  · have l := hx.strip_le a t
    rw [sup_eq_left.mpr hl] at l
    have k : R.strip s t (Y ⊓ F.ge t) ≤ (R.strip a t Y ⊓ x) ⊔ shift o s := by
      rw [← R.sup_strip_left hs]
      exact sup_le_sup
        (le_inf (R.strip_mono _ _ inf_le_left) ((R.strip_mono _ _ inf_le_right).trans l)) le_rfl
    apply le_trans _ (sub_le_sub (rk_mono k) le_rfl)
    rw [R.rk_strip hst]
    linarith
  · refine sub_le_sub (rk_mono (le_inf ?_ ?_)) le_rfl
    · rw [← R.sup_strip_left hs]
      exact sup_le_sup inf_le_left le_rfl
    · refine le_trans ?_ ((hx.clip_le hst).trans (R.strip_mono _ _ (F.gt_le_ge _)))
      exact le_inf (sup_le_sup inf_le_right le_rfl)
        (sup_le (inf_le_left.trans (R.strip_le (hs.trans hst) Y)) (shift_mono le_rfl hst))

theorem layer_gap (R : Prism L o) (hab : a ≤ b) (x : X) (Y Z : L) :
    rk (R.strip a b Y ⊓ x) - rk (R.strip a b Z ⊓ x) ≤ (b-a) * gap Y Z := by
  let u := R.strip a b Y
  let v := R.strip a b Z
  calc
    _ ≤ gap (u ⊓ x) (v ⊓ x) := sub_le_sub le_rfl (rk_mono inf_le_right)
    _ ≤ gap u v + gap x x := (le_add_of_nonneg_left
      (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)
    _ ≤ rk u - rk (R.strip a b (Y ⊓ Z)) := by
      rw [gap_self, add_zero]
      exact sub_le_sub le_rfl (rk_mono (le_inf (R.strip_mono _ _ inf_le_left)
        (R.strip_mono _ _ inf_le_right)))
    _ = _ := by
      dsimp [u, gap]
      rw [R.rk_strip hab, R.rk_strip hab]
      ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick
