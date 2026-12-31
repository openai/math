module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Choosing a threshold

A one-dimensional averaging lemma for the matching cost (§16). At scale
`s = (1/8)^n`, charge

* a two-step increase `m(n+2)-m(n)` of a bounded monotone potential, and
* a difference, over a window of length `2s`, in a monotone toll function
  (it may change arbitrarily from one scale to the next, growing like `2^n`).

There is a threshold where total charges are bounded independently of scale.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Scan

open MeasureTheory intervalIntegral Set Filter

@[expose] public def s (n : ℕ) : ℝ := (1/8) ^ n
public theorem small (n) : 0 < s n ∧ s n ≤ 1 :=
  ⟨by unfold s; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
public theorem step (n) : s (n+1) = s n / 8 := by rw [s, s, pow_succ]; ring
public theorem tends : Tendsto s atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {f : ℝ → ℝ} {M : ℝ}

private structure Range (f : ℝ → ℝ) (M : ℝ) : Prop where
  meas : Measurable f
  nn (x) : 0 ≤ f x
  le (x) : f x ≤ M

namespace Range
variable (h : Range f M)
include h

private theorem shift (d) : Range (fun x => f (x-d)) M :=
  ⟨h.meas.comp (measurable_id.sub_const d), fun _ => h.nn _, fun _ => h.le _⟩

private theorem integr {a b} : IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_const (c := M)).mono_fun h.meas.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖f x‖ ≤ ‖M‖
    rw [Real.norm_of_nonneg (h.nn x)]
    exact (h.le x).trans (le_abs_self _)

private theorem avg {a b} (hab : a ≤ b) :
    ∫ x in a..b, f x ∈ Icc 0 ((b-a)*M) := by
  refine ⟨intervalIntegral.integral_nonneg hab fun x _ => h.nn _, ?_⟩
  simpa using intervalIntegral.integral_mono hab h.integr intervalIntegrable_const h.le

private theorem move {d} (hd : 0 ≤ d) :
    |(∫ x in 0..1, f (x-d)) - ∫ x in 0..1, f x| ≤ d*M := by
  rw [integral_comp_sub_right]
  have chain (a b c : ℝ) :=
    integral_add_adjacent_intervals (a := a) (b := b) (c := c) h.integr h.integr
  obtain ⟨_, _⟩ := h.avg (sub_le_self 0 hd)
  obtain ⟨_, _⟩ := h.avg (sub_le_self 1 hd)
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [chain (0-d) 0 1, chain (0-d) (1-d) 1]

end Range

private def avg (f : ℝ → ℝ) := ∫ x in 0..1, f x

private theorem low (g : ℕ → ℝ → ℝ) {x y : ℝ} (hy : 0 ≤ y)
    (Rg : ∀ n, ∃ M, Range (g n) M) (mg : Monotone g)
    (ag : ∀ n, avg (g n) ≤ x) (xy : x < y) :
    ∃ t ∈ Ioc (0:ℝ) 1, ∀ n, g n t ≤ y := by
  choose k r using Rg
  by_contra! h
  let F n t := min (g n t) y
  have b n : Range (F n) y :=
    ⟨(r n).meas.min measurable_const, fun _ => le_min ((r n).nn _) hy, fun _ => min_le_right ..⟩
  have lim : Tendsto (fun n => avg (F n)) atTop (nhds (avg fun _ => y)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => y)
      (Eventually.of_forall fun n => (b n).meas.aestronglyMeasurable) _
      intervalIntegrable_const
    · exact Eventually.of_forall fun t ht => by
        obtain ⟨n, hn⟩ := h t (by simpa [uIoc_of_le] using ht)
        exact tendsto_const_nhds.congr'
          ((eventually_ge_atTop n).mono fun _ hm => (min_eq_right (hn.le.trans (mg hm t))).symm)
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t _ => by
        rw [Real.norm_of_nonneg ((b n).nn _)]
        exact (b n).le _
  simp only [avg, intervalIntegral.integral_const, sub_zero, one_smul] at lim
  exact xy.not_ge (le_of_tendsto' lim fun n => (intervalIntegral.integral_mono zero_le_one
    (b n).integr (r n).integr (fun _ => min_le_left ..)).trans (ag n))

variable (m p : ℕ → ℝ → ℝ)

private theorem radd {g : ℝ → ℝ} {N} (u : Range f M) (v : Range g N) :
    Range (fun x => f x + g x) (M+N) ∧
    avg (fun x => f x + g x) = avg f + avg g :=
  ⟨⟨u.meas.add v.meas, fun _ => add_nonneg (u.nn _) (v.nn _),
      fun _ => add_le_add (u.le _) (v.le _)⟩,
    intervalIntegral.integral_add u.integr v.integr⟩

private theorem rsub {g : ℝ → ℝ} {N} (u : Range f M) (v : Range g N) (h : g ≤ f) :
    Range (fun x => f x - g x) M ∧
    avg (fun x => f x - g x) = avg f - avg g :=
  ⟨⟨u.meas.sub v.meas, fun _ => sub_nonneg.mpr (h _),
      fun _ => (sub_le_self _ (v.nn _)).trans (u.le _)⟩,
    intervalIntegral.integral_sub u.integr v.integr⟩

/-- Threshold charges: two-step increase at t−s/32, plus toll increment. -/
@[expose] public def charge (n : ℕ) (t : ℝ) : ℝ :=
  (m (n+2) (t - s n / 32) - m n (t - s n / 32)) +
  (p n t - p n (t - 3 * s n))

private def tail (n : ℕ) (M : ℝ) := 8 * s n * (2^n * M)

private theorem bounds (n : ℕ) (M0 : 0 < M)
    (U : ∀ i, Range (m i) M)
    (P : ∀ i, Range (p i) (2^i * M))
    (mu : Monotone m) (mp : ∀ i, Monotone (p i)) :
    Range (charge m p n) (M + 2^n * M) ∧
    avg (charge m p n) ≤ avg (m (n+2)) - avg (m n) + (tail n M - tail (n+1) M) := by
  have hs := (small n).1.le
  have hs₃ : 0 ≤ 3 * s n := by positivity
  obtain ⟨um, em⟩ := rsub (U (n+2)) (U n) (mu (by omega))
  obtain ⟨pp, ep⟩ := rsub (P n) ((P n).shift _) fun _ => mp n (sub_le_self _ hs₃)
  obtain ⟨ra, ea⟩ := radd (um.shift (s n / 32)) pp
  refine ⟨ra, ea.le.trans ?_⟩
  rw [ep, ← em]
  unfold tail
  rw [step, pow_succ]
  unfold avg
  have sm : 0 ≤ s n * M := by positivity
  linarith only [abs_le.mp (um.move (show 0 ≤ s n / 32 by positivity)) |>.2,
    abs_le.mp ((P n).move hs₃) |>.1,
    sm, mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)) sm]

/-- Averaging. At some threshold we have bounded cumulative charges. -/
public theorem choose (M0 : 0 < M)
    (mmeas : ∀ i, Measurable (m i))
    (m0 : ∀ i x, 0 ≤ m i x) (mle : ∀ i x, m i x ≤ M)
    (p0 : ∀ i x, 0 ≤ p i x) (ple : ∀ i x, p i x ≤ 2^i * M)
    (mu : Monotone m) (mp : ∀ i, Monotone (p i)) :
    ∃ t ∈ Ioc (0:ℝ) 1, ∃ g : ℕ → ℝ, g 0 = 0 ∧
      (∀ n, g n + charge m p n t = g (n+1)) ∧ ∀ n, g n ≤ 11*M := by
  have u i : Range (m i) M := ⟨mmeas i, m0 i, mle i⟩
  have mi i : avg (m i) ∈ Icc 0 M := by simpa [avg] using (u i).avg zero_le_one
  have h n := bounds m p n M0 u (fun i => ⟨(mp i).measurable, p0 i, ple i⟩) mu mp
  let g : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) fun n w t => w t + charge m p n t
  have r n : ∃ k, Range (g n) k := by
    induction n with
    | zero => exact ⟨0, measurable_const, fun _ => le_rfl, fun _ => le_rfl⟩
    | succ n ih =>
      obtain ⟨_, r⟩ := ih
      exact ⟨_, (radd r (h n).1).1⟩
  have avg_bound (n) :
      avg (g n) ≤ avg (m n) + avg (m (n+1)) + 8*M - tail n M := by
    induction n with
    | zero =>
      have z : avg (g 0) = 0 := intervalIntegral.integral_zero ..
      rw [z, tail, s, pow_zero, pow_zero]
      linarith only [(mi 0).1, (mi 1).1]
    | succ n ih =>
      obtain ⟨_, a⟩ := r n
      exact (radd a (h n).1).2.le.trans (by linarith only [ih, (h n).2])
  have cheap n : avg (g n) ≤ 10 * M := by
    have z : 0 ≤ tail n M := by have := (small n).1; unfold tail; positivity
    linarith only [avg_bound n, (mi n).2, (mi (n+1)).2, z]
  obtain ⟨t, ht, l⟩ := low g (show 0 ≤ 11*M by positivity) r
    (monotone_nat_of_le_succ fun n t => le_add_of_nonneg_right ((h n).1.nn t))
    cheap (by linarith only [M0])
  exact ⟨t, ht, fun n => g n t, rfl, fun _ => rfl, l⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Scan
