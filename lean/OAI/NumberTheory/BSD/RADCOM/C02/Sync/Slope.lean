module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Units

/-!
# Local-scale comparison

A slope is attainable if a lower bound at some positive time
holds in all sufficiently late samples. Transfers propagate
discounted mean lower bounds to later scales.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {P : Type} {ν : P → ℝ}

section
variable (R : Rhythm ν)

/-- Simple tail majorant. -/
def tail (i : ℕ) := R.rate i + 2 * R.rate (i+1)

lemma tail_nonneg (i : ℕ) : 0 ≤ tail R i :=
  add_nonneg (R.pos _).le (mul_nonneg zero_le_two (R.pos _).le)

private lemma half_rate : ∀ᶠ i in atTop, R.rate (i+1) ≤ (1/2) * R.rate i :=
  (R.fast.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).mono
    fun i h => ((div_lt_iff₀ (R.pos i)).mp h).le

lemma tail_decr : ∀ᶠ i in atTop, tail R (i+1) + R.rate i ≤ tail R i :=
  ((tendsto_add_atTop_nat 1).eventually (half_rate R)).mono fun i h => by
    unfold tail; linarith

lemma tail_ratio : Tendsto (fun i => tail R i / R.rate i) atTop (𝓝 1) := by
  have h := (R.fast.const_mul 2).const_add 1
  rw [mul_zero, add_zero] at h
  exact h.congr (fun i => by rw [tail, add_div, div_self (R.pos i).ne', mul_div_assoc])


lemma rate_small : Tendsto R.rate atTop (𝓝 0) := by
  refine Summable.tendsto_atTop_zero
    (summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num) ?_)
  simpa only [Real.norm_eq_abs, abs_of_pos (R.pos _)] using half_rate R

/-- Auxiliary zoom. -/
def medium (i : ℕ) := Real.sqrt (R.rate i)

lemma medium_pos (i : ℕ) : 0 < medium R i := Real.sqrt_pos.mpr (R.pos i)

lemma medium_small : Tendsto (medium R) atTop (𝓝 0) := by
  unfold medium
  simpa using (rate_small R).sqrt

lemma medium_ratio : Tendsto (fun i => tail R i / medium R i) atTop (𝓝 0) := by
  have h := (tail_ratio R).mul (medium_small R)
  rw [one_mul] at h
  exact h.congr fun i => by
    rw [show R.rate i = medium R i * medium R i from (Real.mul_self_sqrt (R.pos i).le).symm,
      div_mul_eq_div_div, div_mul_cancel₀ _ (medium_pos R i).ne']

lemma avg_congr [Fintype P] (i : ℕ) {f g : R.Beat → ℝ}
    (e : ∀ v j, f ⟨i, v, j⟩ = g ⟨i, v, j⟩) :
    R.avg i f = R.avg i g := by
  simp only [Rhythm.avg, e]

end

variable {F : Frame} [Copies F] {S : Signals F} {A : F} {R : Rhythm ν}

def attainable (r : R.Beat → Room S) (z : Broadcast S A) (m : Cue A) : Set ℝ :=
  {d | ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in atTop, ∀ v j, t*d ≤ (r ⟨i, v, j⟩).pairing z m t}

/-- Common slope. -/
def slope (r : R.Beat → Room S) (z : Broadcast S A) (m : Cue A) : ℝ :=
  sSup (attainable r z m)

/-- Zoomed excess. -/
def excess (r : R.Beat → Room S) (s : ℕ → ℝ)
    (z : Broadcast S A) (m : Cue A) (t : ℝ) (i : R.Beat) : ℝ :=
  ((r i).zoom (s i.i)).pairing z m t - t * slope r z m

open OAI.NumberTheory.RankCircuits

variable {r : R.Beat → Room S} (hr : Clear r)
include hr

section
variable (z : Broadcast S A) (m : Cue A)

lemma attainable_nonempty : (attainable r z m).Nonempty := by
  obtain ⟨C, h⟩ := pairing_bound hr z m
  exact ⟨-C, 1, zero_lt_one, .of_forall fun _ _ _ => by
    rw [mul_neg]
    exact (abs_le.mp (h _ zero_le_one)).1⟩

lemma attainable_bdd [Nonempty P] : BddAbove (attainable r z m) := by
  obtain ⟨C, h⟩ := pairing_bound hr z m
  use C
  rintro d ⟨t, ht, he⟩
  obtain ⟨i, hi⟩ := he.exists
  inhabit P
  obtain ⟨j⟩ := (R.mean i default).nonempty
  exact le_of_mul_le_mul_left ((hi _ j).trans (abs_le.mp (h _ ht.le)).2) ht

variable {s : ℕ → ℝ} (pos : ∀ i, 0 < s i) {t : ℝ} (ht : 0 < t)
include pos ht

lemma excess_bounded : Mean.Bounded (excess r s z m t) := by
  refine Mean.Bounded.sub ?_ (.const _)
  obtain ⟨C, h⟩ := pairing_bound (clear_zoom hr _ (fun i => pos i.i)) z m
  exact ⟨_, fun i => h i ht.le⟩

lemma excess_lower (small : Tendsto s atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ v j, -ε ≤ excess r s z m t ⟨i, v, j⟩ := by
  obtain ⟨d, ⟨u, hu, h⟩, hd⟩ := exists_lt_of_lt_csSup (attainable_nonempty hr z m)
    (show (t*slope r z m - ε)/t < slope r z m from (div_lt_iff₀' ht).mpr (by linarith))
  filter_upwards [h, (small.mul_const t).eventually
    (gt_mem_nhds (show 0*t < u by simpa))] with i hi he v j
  rw [excess, pairing_zoom hr _ (pos _), le_sub_iff_add_le, le_div_iff₀' (pos _)]
  apply le_trans _ (pairing_lower hr _ z m (mul_nonneg (pos i).le ht.le) he.le (hi v j))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [(div_lt_iff₀' ht).mp hd]) (pos _).le

end

variable [Fintype P] [Nonempty P] (tr : R.Transfers r)
variable (z : Broadcast S A) (m : Cue A)
include tr

lemma cost_nonneg : 0 ≤ z.cost := by
  inhabit P
  obtain ⟨j⟩ := (R.mean 1 default).nonempty
  have h := tr 0 default j z (.anchor A 0) 1 zero_lt_one
  simp only [pairing_silent hr, Rhythm.diff_const] at h
  exact nonneg_of_mul_nonneg_right h (div_pos (R.pos _) R.mass_pos)

lemma slope_majorant :
    ∀ᶠ i in atTop, ∀ t : ℝ, 0 < t →
      R.avg i (fun a => (r a).pairing z m t) ≤
        t * slope r z m + tail R i * (z.cost / R.mass) := by
  filter_upwards [eventually_forall_ge_atTop.mpr (tail_decr R)] with i hi t ht
  let D := z.cost / R.mass
  have hD : 0 ≤ D := div_nonneg (cost_nonneg hr tr z) R.mass_pos.le
  let f (a) := (r a).pairing z m t
  obtain ⟨_, b⟩ := pairing_bound hr z m
  have bd : Mean.Bounded f := ⟨_, fun a => b a ht.le⟩
  let s := R.avg i f - tail R i * D
  have step (k) (hk : i ≤ k) (low : s + tail R k * D ≤ R.avg k f)
      (v j) : s + tail R (k+1)*D ≤ f ⟨k+1, v, j⟩ := by
    have h : R.avg k f - f ⟨k+1, v, j⟩ ≤ R.rate k * D := by
      rw [show R.rate k * D = R.rate k / R.mass * z.cost by dsimp [D]; ring]
      exact tr k v j z m t ht
    linarith [mul_le_mul_of_nonneg_right (hi k hk) hD]
  have low (k) (hk : i ≤ k) : s + tail R k * D ≤ R.avg k f := by
    induction k, hk using Nat.le_induction with
    | base => exact (sub_add_cancel ..).le
    | succ k hk ik =>
      rw [← R.avg_const (k+1) (s + _)]
      refine R.avg_mono _ (.const _) bd ?_
      rintro ⟨_, v, j⟩ rfl
      exact step k hk ik v j
  rw [← sub_le_iff_le_add, ← div_le_iff₀' ht]
  refine le_csSup (attainable_bdd hr z m) (show s/t ∈ _ from ⟨t, ht, ?_⟩)
  filter_upwards [eventually_gt_atTop i] with k hk
  cases k with
  | zero => omega
  | succ k =>
    intro v j
    rw [mul_div_cancel₀ _ ht.ne']
    have kge : i ≤ k := by omega
    exact (le_add_of_nonneg_right (mul_nonneg (tail_nonneg ..) hD)).trans
      (step k kge (low k kge) v j)

lemma excess_upper {s : ℕ → ℝ} (pos : ∀ i, 0 < s i)
    {l : ℝ} (ratio : Tendsto (fun i => tail R i / s i) atTop (𝓝 l))
    {t : ℝ} (ht : 0 < t) (C : ℝ) (hC : l * (z.cost / R.mass) < C) :
    ∀ᶠ i in atTop, R.avg i (excess r s z m t) ≤ C := by
  filter_upwards [slope_majorant hr tr z m,
    (ratio.mul_const _).eventually (gt_mem_nhds hC)] with i hi hC
  let f a := (r a).pairing z m (s i * t)
  have e := avg_congr R i (f := fun a => s i * excess r s z m t a)
    (g := fun a => f a + (-(s i * t * slope r z m))) (fun v j => by
      rw [excess, pairing_zoom hr _ (pos _), mul_sub, mul_div_cancel₀ _ (pos i).ne',
        ← mul_assoc]; rfl)
  rw [R.avg_const_mul, R.avg_add, R.avg_const] at e
  refine le_trans ?_ hC.le
  rw [div_mul_eq_mul_div, le_div_iff₀' (pos i), e]
  exact sub_le_iff_le_add'.mpr (hi _ (mul_pos (pos i) ht))

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
