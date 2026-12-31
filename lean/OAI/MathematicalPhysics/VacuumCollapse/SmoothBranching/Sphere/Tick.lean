module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Slow cycles

An averaging device used in the geometry transfer of Xe: period rates
are controlled by averages of the rates seen on windows. This applies,
for example, to logarithmic multipliers of null rays. We formulate the
bound additively and one-sidedly, allowing applications to cocycles on
bundles of rank greater than one (log norm of matrices).

We allow also for repeated cycles: a period `P` is an integer number
of slow cycles of length `Q`. It is not necessary that `P/Q` be limited.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

open Ultra Filter Set MeasureTheory
open scoped Topology

/-- `u` is the limiting phase, modulo one. -/
def Tick (P s : Hy ℝ) (u : ℝ) : Prop := ∃ k : Hy ℤ, Near (𝓝 u) (s / P - k)

theorem exists_tick_unit (P s : Hy ℝ) : ∃ u ∈ Icc (0 : ℝ) 1, Tick P s u := by
  let k : Hy ℤ := ⌊s / P⌋
  let x : Hy ℝ := s / P - k
  have hx : Ev (x ∈ Icc (0 : ℝ) 1) :=
    Ev.of_forall ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨u, umem, hu⟩ := isCompact_Icc.ultrafilter_le_nhds' (ultra.map @x) hx
  exact ⟨u, umem, k, hu⟩

theorem exists_tick (P s : Hy ℝ) : ∃ u, Tick P s u := by
  obtain ⟨u, -, h⟩ := exists_tick_unit P s
  exact ⟨u, h⟩

variable {P s t : Hy ℝ} {u : ℝ}

theorem Tick.neg (h : Tick P s u) : Tick P (-s) (-u) := by
  rcases h with ⟨k, hk⟩
  refine ⟨-k, hk.tendsto.neg.congr' ?_⟩
  filter_upwards with i
  rw [Int.cast_neg, neg_div]
  ring

theorem Tick.shift_small (h : Tick P s u) (hd : Near (𝓝 0) ((t - s) / P)) : Tick P t u := by
  rcases h with ⟨k, hk⟩
  have hc := hk.tendsto.add hd.tendsto
  rw [add_zero] at hc
  refine ⟨k, hc.congr' ?_⟩
  filter_upwards with i
  ring

theorem Tick.shift (h : Tick P s u) (hP : Near atTop P) (hfinite : t - s ≲ 1) :
    Tick P t u := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hfinite
  have hm : Ev (t - s ∈ Icc (-C) C) := hC.mono (fun hc => abs_le.mp hc)
  obtain ⟨v, -, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' (ultra.map (fun _ : UIdx => t - s)) hm
  have hd : Near (𝓝 v) (t - s) := hv
  exact h.shift_small (hd.tendsto.div_atTop hP.tendsto)

theorem Tick.map {α : Type*} [TopologicalSpace α] {f : ℝ → α} (h : Tick P s u)
    (hc : ContinuousAt f u) (hf : Function.Periodic f 1) : Near (𝓝 (f u)) (f (s / P)) := by
  rcases h with ⟨k, hk⟩
  refine (hc.tendsto.comp hk.tendsto).congr' ?_
  filter_upwards with i
  simpa only [Function.comp_apply, zsmul_eq_mul, mul_one] using hf.sub_zsmul_eq (x := s / P) k

variable {f : ℝ → ℝ}

open intervalIntegral

theorem Tick.integral_lower (h : Tick P t u) (hP : Near atTop P)
    (hc : Continuous f) (hf : Function.Periodic f 1)
    (hle : Ev (s ≤ t)) (hfin : t - s ≲ 1) {b : ℝ} (hb : b < f u) :
    Ev ((t - s) * b ≤ ∫ x in s..t, f (x / P)) := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hfin
  have low : Ev (∀ x ∈ Icc s t, b ≤ f (x / P)) := by
    refine ev_forall.mpr (fun x => ev_imp.mpr fun hx => ?_)
    have hxt : x - t ≲ 1 := by
      refine bound_one_iff.mpr ⟨C, ?_⟩
      filter_upwards [hx, hC] with i hx hC
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      exact (show -(x - t) ≤ t - s by linarith only [hx.1]).trans
        ((le_abs_self _).trans hC)
    exact ((h.shift hP hxt).map hc.continuousAt hf).ev (le_mem_nhds hb)
  filter_upwards [hle, low] with i hle low
  have ci : Continuous (fun x : ℝ => f (x / P)) := hc.comp (continuous_id.div_const P)
  calc
    _ = ∫ _ in s..t, b := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ _ := integral_mono_on hle intervalIntegrable_const (ci.intervalIntegrable _ _) low

private theorem edge_aux (S : Set ℝ) (hne : S.Nonempty) (hb : BddBelow S) {δ : ℝ}
    (hδ : 0 < δ) : ∃ x ∈ S, ∀ y ∈ S, x - δ < y := by
  obtain ⟨x, hx, h⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S + δ by linarith)
  exact ⟨x, hx, fun _ hy => (show x - δ < sInf S by linarith).trans_le (csInf_le hb hy)⟩

private theorem edge (hP : Near atTop P) (S : Hy (Set ℝ)) (hne : Ev S.Nonempty)
    (hb : Ev (BddBelow S)) :
    ∃ x : Hy ℝ, Ev (x ∈ S) ∧ ∀ δ : ℝ, 0 < δ → Ev (∀ y ∈ S, x - δ < y) := by
  let d : Hy ℝ := P⁻¹
  have hd : Near (𝓝 0) d := hP.tendsto.inv_tendsto_atTop
  have aux : Ev (∃ x ∈ S, ∀ y ∈ S, x - d < y) := by
    filter_upwards [hne, hb, hP.ev (eventually_gt_atTop 0)] with i hne hb hp
    exact edge_aux _ hne hb (inv_pos.mpr hp)
  obtain ⟨x, hx⟩ := ev_exists.mp aux
  refine ⟨x, hx.left, fun δ hδ => ?_⟩
  filter_upwards [hx.right, hd.ev (ge_mem_nhds hδ)] with i h hδ
  exact fun y hy => (sub_le_sub_left hδ _).trans_lt (h y hy)

/-- Repetition relation for a slow cycle. -/
structure Looping (P Q : Hy ℝ) : Prop where
  big : Near atTop Q
  multiple : Ev (∃ z : ℤ, 0 < z ∧ P = z * Q)

variable {Q : Hy ℝ}

theorem Looping.once (hP : Near atTop P) : Looping P P :=
  ⟨hP, Ev.of_forall ⟨1, zero_lt_one, by rw [Int.cast_one, one_mul]⟩⟩

theorem Looping.long (h : Looping P Q) : Near atTop P := by
  refine near_atTop.mpr fun r => ?_
  filter_upwards [h.multiple, near_atTop.mp h.big (max r 0)] with i hm hq
  obtain ⟨z, hz, e⟩ := hm
  have h1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  rw [e]
  exact (max_le_iff.mp hq).1.trans (le_mul_of_one_le_left (max_le_iff.mp hq).2 h1)

/-- Upper bound on period growth from window tests.

Here `h` might be a log norm and `f` a rate seen at the phase. `tiny` bounds
growth on bounded windows at the beginning. The hypothesis `step` controls
growth on some fixed window ending at each point far from the beginning. -/
theorem tick_mean_le {a : Hy ℝ} {h : Hy (ℝ → ℝ)}
    (l : Looping P Q) (hc : Continuous f) (hf : Function.Periodic f 1)
    (tiny : ∀ t : Hy ℝ, Ev (t ∈ Icc a (a + P)) → t - a ≲ 1 →
      ∃ c : ℝ, Ev (h t - h a ≤ c))
    (step : ∀ t : Hy ℝ, Ev (t ∈ Icc a (a + P)) → Near atTop (t - a) →
      ∀ u, Tick Q t u → ∀ δ : ℝ, 0 < δ →
        ∃ D : ℝ, 0 < D ∧ Ev (h t - h (t - D) ≤ D * (f u + δ))) :
    ∀ ε : ℝ, 0 < ε → Ev (h (a + P) - h a ≤ P * ((∫ x in (0 : ℝ)..1, f x) + ε)) := by
  intro ε he
  have hP := l.long
  -- Add slope ε / 2 and leave ε / 2 for startup error.
  let r := ε / 2
  have hr : 0 < r := half_pos he
  have er : ε = r + r := by dsimp [r]; ring
  let bad : Hy (Set ℝ) :=
    { t ∈ Icc a (a + P) | (∫ x in a..t, f (x / Q)) + (t - a) * r + P * r < h t - h a }
  by_contra hfail
  have hne : Ev bad.Nonempty := by
    filter_upwards [ev_not.mpr hfail, hP.ev (eventually_gt_atTop 0), l.multiple,
      l.big.ev (eventually_gt_atTop 0)] with i hi hp hm hq
    refine ⟨a + P, ⟨le_add_of_nonneg_right hp.le, le_rfl⟩, ?_⟩
    obtain ⟨z, -, e⟩ := hm
    have hd : P / Q = z • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one, e, mul_div_cancel_right₀ _ hq.ne']
    rw [integral_comp_div _ hq.ne', add_div, hd,
      hf.intervalIntegral_add_zsmul_eq _ _ hc.intervalIntegrable,
      hf.intervalIntegral_add_eq (a / Q) 0, zero_add, smul_eq_mul, zsmul_eq_mul,
      add_sub_cancel_left]
    refine lt_of_eq_of_lt ?_ (lt_of_not_ge hi)
    rw [e, er]
    ring
  have hb : Ev (BddBelow bad) :=
    Ev.of_forall ⟨a, fun _ ht => ht.1.1⟩
  -- Choose a bad time infinitesimally close to the first failure.
  obtain ⟨t, ht, first⟩ := edge hP bad hne hb
  have ht' : Ev (t ∈ Icc a (a + P)) := ht.mono (fun h => h.1)
  have hle : Ev (a ≤ t) := ht'.mono (fun h => h.1)
  obtain ⟨u, hu⟩ := exists_tick Q t
  -- It must be far out, as bounded windows only use up limited error.
  have hfar : Near atTop (t - a) := by
    refine near_atTop.mpr (fun B => ?_)
    by_contra hB
    have bd : t - a ≲ 1 := by
      refine bound_one_iff.mpr ⟨B, ?_⟩
      filter_upwards [ev_not.mpr hB, hle] with i h ha
      rw [abs_of_nonneg (sub_nonneg.mpr ha)]
      exact le_of_not_ge h
    obtain ⟨c, hc'⟩ := tiny t ht' bd
    let v := min (-1) (f u - 1)
    have hv : v ≤ 0 := (min_le_left ..).trans (by norm_num)
    have low := hu.integral_lower l.big hc hf hle bd (b := v)
      ((min_le_right ..).trans_lt (by linarith))
    have big : Ev (c - B * v ≤ P * r) := by
      exact (near_atTop.mp hP ((c - B * v) / r)).mono (fun h => (div_le_iff₀ hr).mp h)
    apply ev_const.mp
    filter_upwards [hc', ht, low, big, ev_not.mpr hB] with i hc' ht low big hB
    have vv := mul_le_mul_of_nonpos_right (le_of_not_ge hB) hv
    have pos := mul_nonneg (sub_nonneg.mpr ht.1.1) hr.le
    linarith only [hc', ht.2, low, big, vv, pos]
  -- On some window ending there we only grew at the local rate, so
  -- at its left endpoint we'd already have a bad time.
  obtain ⟨D, hD, inc⟩ := step t ht' hfar u hu (r / 2) (half_pos hr)
  have td : Ev (t - D ≤ t) := Ev.of_forall (sub_le_self _ hD.le)
  have fin : t - (t - D) ≲ 1 := by simpa using Bound.const D
  have low := hu.integral_lower l.big hc hf td fin (b := f u - r / 2) (by linarith only [hr])
  apply ev_const.mp
  filter_upwards [ht, first D hD, low, inc, near_atTop.mp hfar D] with i ht fst low inc far
  apply lt_irrefl (t - D)
  apply fst
  refine ⟨⟨by linarith only [far], (sub_le_self _ hD.le).trans ht.1.2⟩, ?_⟩
  have hi : ∀ x y, IntervalIntegrable (fun z => f (z / Q)) volume x y :=
    (hc.comp (continuous_id.div_const Q)).intervalIntegrable
  linarith only [ht.2, low, inc, integral_add_adjacent_intervals (hi a (t - D)) (hi _ t)]

private theorem upper {h : Hy (ℝ → ℝ)}
    (l : Looping P Q) (hc : Continuous f) (hf : Function.Periodic f 1)
    (step : ∀ (s t : Hy ℝ) (d u : ℝ), Near (𝓝 d) (t - s) → Tick Q t u →
      Near (𝓝 (d * f u)) (h t - h s)) (a : Hy ℝ) (ε : ℝ) (he : 0 < ε) :
    Ev ((h (a + P) - h a) / P ≤ (∫ x in (0 : ℝ)..1, f x) + ε) := by
  have tiny : ∀ t : Hy ℝ, Ev (t ∈ Icc a (a + P)) → t - a ≲ 1 → ∃ c : ℝ, Ev (h t - h a ≤ c) := by
    intro t _ ht
    obtain ⟨C, hC⟩ := bound_one_iff.mp ht
    have hm : Ev (t - a ∈ Icc (-C) C) := hC.mono (fun h => abs_le.mp h)
    obtain ⟨d, -, hd⟩ := isCompact_Icc.ultrafilter_le_nhds' (ultra.map (fun _ : UIdx => t - a)) hm
    obtain ⟨u, hu⟩ := exists_tick Q t
    exact ⟨_, (step a t d u hd hu).ev (ge_mem_nhds (lt_add_one _))⟩
  have pos := l.long.ev (eventually_gt_atTop 0)
  refine Ev.mp (tick_mean_le l hc hf tiny ?_ ε he) (pos.mono (fun hp => (div_le_iff₀' hp).mpr))
  intro t _ _ u hu δ hδ
  have hd : Near (𝓝 1) (t - (t - 1)) := by simp [Near]
  exact ⟨1, one_pos, (step _ t _ _ hd hu).ev (ge_mem_nhds (by linarith))⟩

/-- Two-sided version for a quantity with known rate on each finite window. -/
theorem tick_mean {h : Hy (ℝ → ℝ)}
    (l : Looping P Q) (hc : Continuous f) (hf : Function.Periodic f 1)
    (step : ∀ (s t : Hy ℝ) (d u : ℝ), Near (𝓝 d) (t - s) → Tick Q t u →
      Near (𝓝 (d * f u)) (h t - h s)) (a : Hy ℝ) :
    Near (𝓝 (∫ x in (0 : ℝ)..1, f x)) ((h (a + P) - h a) / P) := by
  rw [Near, Metric.tendsto_nhds]
  intro ε he
  have hi := upper l hc hf step a (ε / 2) (half_pos he)
  have sign (x y : ℝ) : -x - -y = -(x - y) := by ring
  have lo : Ev ((-h (a + P) - -h a) / P ≤ (∫ x in (0 : ℝ)..1, - f x) + ε / 2) := by
    refine upper (h := fun t => -h t) l hc.neg (fun x => congrArg Neg.neg (hf x))
      ?_ a _ (half_pos he)
    intro s t d u hd hu
    simpa only [Near, Pi.neg_apply, mul_neg, sign] using (step s t d u hd hu).tendsto.neg
  filter_upwards [hi, lo] with i hi lo
  rw [intervalIntegral.integral_neg, sign, neg_div] at lo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [he, hi, lo]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
