module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.AddCircle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Setting the pace: numerical choices

As in Xe2 and [V] C8, there are two levels: each primary setting is
travelled with gentle enough angular rates, while the very sharp
marks (pole numbers) are required only after averaging over the
whole cycle.

We have made this a little different by paying a first-order cost
in the red exponent (the source gravity κ) for steering. If
`κ0` was our original exponent, steering with amplitude parameter
`l` creates the exponent

`κ = κ0 + μ * cost`, where `μ = l^2`.

We use no information about `cost` except continuity as a function
of the primary setting.

We choose a loop with two plateaux, one at the default primary setting
where we pay the cost exactly, in the sense that μ=ακ after steering.
This fixes what is needed of α (it has to be small enough to allow such
a choice of μ). Then S can be arbitrarily large. We spend a very large fraction
of our time at a distant primary setting with tiny exponent, so as to hit
the target mean exponent 1/(S−0.7). In the ideal case, the mean amplitude
is then also α/(S−0.7). There are errors, but there is some margin:
the pair of target means meets open conditions.

We do this simultaneously for two chambers. To choose a common
default where the cost-adjusted exponents agree, we use that
before adjustment, each strict ordering occurs. (Or already the
exponents and costs agree at some setting—this includes duplicating
one chamber.)
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Tempo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
noncomputable section

open Geometry.Sheet SmoothBranching.Frame Filter Set
open scoped Matrix Topology

/-- Four marks along a loop of stationary horizons. -/
structure Band where
  κ : ℝ → ℝ
  b : ℝ → V 2
  k : ℝ → ℝ
  μ : ℝ → ℝ

/-- Average of a scalar quantity. -/
def avg (f : ℝ → ℝ) : ℝ := ∫ u in (0:ℝ)..1, f u

/-- Desired sharp numerical windows for the four marks on average. -/
structure Sharp (a S : ℕ) (κ : ℝ) (b : V 2) (k μ : ℝ) : Prop where
  pole : PoleNumbers a κ b k
  plan : |κ⁻¹ + 1/2 - (S - 0.2)| < (S : ℝ)⁻¹
  scale : μ ∈ Ioo (0.5 * common a * κ) (2 * common a * κ)
  ma : 1.004 * κ < 1.01 / S
  rear : 0.0008 * κ < 0.001 / S

/-- Pointwise and average properties of the band. -/
structure Cycle (a S : ℕ) (B : Band) : Prop where
  κ_continuous : Continuous B.κ
  κ_periodic : Function.Periodic B.κ 1
  b_continuous : Continuous B.b
  b_periodic : Function.Periodic B.b 1
  k_continuous : Continuous B.k
  k_periodic : Function.Periodic B.k 1
  μ_continuous : Continuous B.μ
  μ_periodic : Function.Periodic B.μ 1
  κ_pos (u) : 0 < B.κ u
  b_pos (u i) : 0 < B.b u i
  b_split (u) : B.b u 0 < B.b u 1
  b_small (u i) : B.b u i < 2 * common a * B.κ u
  k_mem (u) : B.k u ∈ Icc (B.κ u) (1.05 * B.κ u)
  μ_mem (u) : B.μ u ∈ Ioo 0 (2 * common a * B.κ u)
  sharp : Sharp a S (avg B.κ) (fun i => avg fun u => B.b u i) (avg B.k) (avg B.μ)

/-- Schedule for the crossing part of the path. -/
structure Schedule where
  /-- Primary setting as a function of phase. -/
  loop : ℝ → ℝ
  /-- Two controls. -/
  d : ℝ
  e : ℝ
  /-- Amplitude parameter as a function of the primary setting. -/
  l : ℝ → ℝ

def rates (d μ : ℝ) : V 2 := ![μ * (1 + d), μ * (1 - d)]

def Schedule.band (t : Schedule) (κ0 cost : ℝ → ℝ) : Band :=
  let μ (u) := t.l (t.loop u) ^ 2
  let κ (u) := κ0 (t.loop u) + μ u * cost (t.loop u)
  ⟨κ, fun u => rates t.d (μ u), fun u => κ u + μ u * t.e, μ⟩

/-- Schedule chosen within the setting-dependent amplitude constraint. -/
structure Schedule.Meets (t : Schedule) (κ0 cost maxAmp : ℝ → ℝ) (a S : ℕ) : Prop where
  loop_continuous : Continuous t.loop
  loop_even (u) : t.loop (-u) = t.loop u
  loop_periodic : Function.Periodic t.loop 1
  l_continuous : Continuous t.l
  l_mem (p) : t.l p ∈ Ioo 0 (maxAmp p)
  d_small : |t.d| < 0.1
  e_small : |t.e| < 0.1
  cost_small (p) : |t.l p ^ 2 * cost p| < 0.0001 * κ0 p
  cycle : Cycle a S (t.band κ0 cost)

/-! ## Amplitudes -/

/-- An admissible amplitude choice achieving the ideal ratio at
the default primary setting. -/
private structure Amplitude (κ0 cost : Bool → ℝ → ℝ) (maxAmp : ℝ → ℝ)
    (α r k : ℝ) (μ : ℝ → ℝ) : Prop where
  continuous : Continuous μ
  pos (p) : 0 < μ p
  small (p) : μ p < maxAmp p ^ 2
  cost_small (b p) : |μ p * cost b p| < 0.0001 * κ0 b p
  rate (b p) : μ p ≤ α * (1.1 * κ0 b p)
  exact (b) : κ0 b r + μ r * cost b r = k
  ratio : μ r = α * k

section
open scoped DecArith RealArith
variable {maxAmp μ : ℝ → ℝ}

private theorem cap {κ0 cost : ℝ → ℝ}
    (cκ : Continuous κ0) (pκ : ∀ p, 0 < κ0 p)
    (cc : Continuous cost) (cm : Continuous maxAmp) (pm : ∀ p, 0 < maxAmp p) :
    ∃ m : ℝ → ℝ, Continuous m ∧ ∀ p, 0 < m p ∧ m p < maxAmp p ^ 2 ∧
      m p * |cost p| < 0.0001 * κ0 p := by
  let frac := fun p => 0.0001 * κ0 p / (|cost p| + 1)
  let m := fun p => min (maxAmp p ^ 2 / 2) (frac p)
  refine ⟨m, ?_, fun p => ?_⟩
  · exact ((cm.pow 2).div_const _).min
      ((continuous_const.mul cκ).div (cc.abs.add continuous_const) fun _ => by positivity)
  · have hm := sq_pos_of_pos (pm p)
    have hk := pκ p
    have hpos : 0 < m p := lt_min (half_pos hm) (by dsimp only [frac]; positivity)
    refine ⟨hpos, (min_le_left ..).trans_lt (half_lt_self hm), ?_⟩
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hpos).trans_le
      ((le_div_iff₀ (by positivity)).mp (min_le_right ..))

variable {κ0 cost : Bool → ℝ → ℝ}

/-- Match the two exponents exactly at a common default setting,
with ideal amplitude ratio and below the caps. -/
private theorem anchor {m : Bool → ℝ → ℝ}
    (cκ : ∀ b, Continuous (κ0 b)) (pκ : ∀ b p, 0 < κ0 b p)
    (cc : ∀ b, Continuous (cost b))
    (sign : ∀ b, ∃ p, κ0 b p < κ0 (!b) p ∨
      κ0 b p = κ0 (!b) p ∧ cost b p = cost (!b) p)
    (cm : ∀ b, Continuous (m b)) (pm : ∀ b p, 0 < m b p) :
    ∀ᶠ α in 𝓝 (0 : ℝ), ∃ r k, 0 < k ∧ ∀ b,
      α * k < m b r ∧ k < 1.1 * κ0 b r ∧ κ0 b r + α * k * cost b r = k := by
  choose p hp using sign
  let d b α r := 1 - α * cost b r
  let f b α r := κ0 b r / d b α r
  have d₀ b r : d b 0 r = 1 := by simp [d]
  have td b r : Tendsto (Function.uncurry (d b)) (𝓝 (0, r)) (𝓝 1) := by
    rw [← d₀ b r]
    exact (continuous_const.sub (continuous_fst.mul ((cc b).comp continuous_snd))).continuousAt
  have tf b r : Tendsto (Function.uncurry (f b)) (𝓝 (0, r)) (𝓝 (κ0 b r)) := by
    have t : Tendsto ((κ0 b) ∘ Prod.snd) (𝓝 ((0 : ℝ), r)) (𝓝 (κ0 b r)) :=
      ((cκ b).comp continuous_snd).continuousAt
    simpa only [div_one] using! t.div (td b r) one_ne_zero
  have side b : ∀ᶠ α in 𝓝 (0 : ℝ), f b α (p b) ≤ f (!b) α (p b) := by
    rcases hp b with h | ⟨h,g⟩
    · exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        (((tf _ _).eventually_lt (tf _ _) h).mono fun _ h => h.le)
    · exact .of_forall fun _ => by dsimp only [f, d]; rw [h, g]
  let I := uIcc (p false) (p true)
  have safe : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ b r, r ∈ I → 0 < d b α r ∧
      α * f b α r < m b r ∧ f b α r < 1.1 * κ0 b r := by
    refine eventually_all.mpr fun b =>
      isCompact_uIcc.eventually_forall_of_forall_eventually fun r _ => ?_
    have x := tf b r
    have y := Tendsto.mul continuous_fst.continuousAt x
    dsimp only at y
    rw [zero_mul] at y
    have z : Tendsto (fun s : ℝ × ℝ => 1.1 * κ0 b s.2) (𝓝 (0, r)) (𝓝 (1.1 * κ0 b r)) :=
      (continuous_const.mul ((cκ b).comp continuous_snd)).continuousAt
    exact ((td b r).eventually (lt_mem_nhds zero_lt_one)).and
      ((y.eventually_lt (((cm b).comp continuous_snd).continuousAt) (pm b r)).and
        (x.eventually_lt z (by darith [pκ b r])))
  filter_upwards [side false, side true, safe] with α lo hi h
  have cf b : ContinuousOn (f b α) I :=
    (cκ b).continuousOn.div (continuous_const.sub (continuous_const.mul (cc b))).continuousOn
      fun r hr => (h b r hr).1.ne'
  obtain ⟨r, hr, he⟩ := isPreconnected_uIcc.intermediate_value₂ left_mem_uIcc right_mem_uIcc
    (cf false) (cf true) lo hi
  refine ⟨r, f false α r, div_pos (pκ _ _) (h _ _ hr).1, fun b => ?_⟩
  have eq : f false α r = f b α r := by cases b; rfl; exact he
  rw [eq]
  obtain ⟨hd, h1, h2⟩ := h b r hr
  refine ⟨h1, h2, ?_⟩
  have hf : f b α r * (1 - α * cost b r) = κ0 b r := div_mul_cancel₀ _ hd.ne'
  rarith [hf]

private theorem amplitude
    (cκ : ∀ b, Continuous (κ0 b)) (pκ : ∀ b p, 0 < κ0 b p)
    (cc : ∀ b, Continuous (cost b))
    (sign : ∀ b, ∃ p, κ0 b p < κ0 (!b) p ∨
      κ0 b p = κ0 (!b) p ∧ cost b p = cost (!b) p)
    (cx : Continuous maxAmp) (px : ∀ p, 0 < maxAmp p) :
    ∀ᶠ a : ℕ in atTop, ∃ r k μ, Amplitude κ0 cost maxAmp (common a) r k μ := by
  choose m cm hm using fun b => cap (cκ b) (pκ b) (cc b) cx px
  have hc : Tendsto common atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hc.eventually (anchor cκ pκ cc sign cm fun b p => (hm b p).1)]
    with a ⟨r, k, hk, h⟩
  let f b p := min (m b p) (common a * (1.1 * κ0 b p))
  let μ p := min (common a * k) (min (f false p) (f true p))
  have pa := common_pos a
  have cf b : Continuous (f b) :=
    (cm b).min (continuous_const.mul (continuous_const.mul (cκ b)))
  have pf b p : 0 < f b p :=
    lt_min (hm b p).1 (mul_pos pa (mul_pos (by norm_num) (pκ _ _)))
  have lf b : common a * k ≤ f b r :=
    le_min (h b).1.le (mul_le_mul_of_nonneg_left (h b).2.1.le pa.le)
  have ratio : μ r = common a * k := min_eq_left (le_min (lf _) (lf _))
  have pos p : 0 < μ p := lt_min (mul_pos pa hk) (lt_min (pf ..) (pf ..))
  have le b p : μ p ≤ f b p :=
    (min_le_right ..).trans (by cases b; exact min_le_left ..; exact min_le_right ..)
  have lm b p : μ p ≤ m b p := (le b p).trans (min_le_left ..)
  refine ⟨r, k, μ, continuous_const.min ((cf _).min (cf _)), pos,
    fun p => (lm false p).trans_lt (hm _ p).2.1, ?_,
    fun b p => (le b p).trans (min_le_right ..), ?_, ratio⟩
  · intro b p
    rw [abs_mul, abs_of_pos (pos p)]
    exact (mul_le_mul_of_nonneg_right (lm b p) (abs_nonneg _)).trans_lt (hm b p).2.2
  · intro b
    rw [ratio]
    exact (h b).2.2

/-! ## Two plateaux -/

private def run (q n u : ℝ) : ℝ :=
  min 1 (max 0 (n * (‖(u : UnitAddCircle)‖ - q / 2)))

private theorem run_cont (q n) : Continuous (run q n) := by
  unfold run
  fun_prop

private theorem run_even (q n u) : run q n (-u) = run q n u := by
  simp [run]

private theorem run_periodic (q n) : Function.Periodic (run q n) 1 := by
  intro u
  simp [run]

open intervalIntegral MeasureTheory

private theorem avg_even {g : ℝ → ℝ} (hg : Continuous g)
    (he : ∀ u, g (-u) = g u) (hp : Function.Periodic g 1) :
    avg g = 2 * ∫ u in (0:ℝ)..1/2, g u := by
  have h : (∫ u in (0:ℝ)..1/2, g u) = ∫ u in (1:ℝ)/2..1, g u := by
    convert integral_comp_sub_left (a := 0) (b := 1/2) g 1 using 1
    · exact integral_congr (fun u _ => by rw [sub_eq_neg_add, hp, he])
    · norm_num
  rw [avg, ← integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1/2))
    (hg.intervalIntegrable _ _), h, two_mul]

private theorem norm_pos_half {u : ℝ} (h : u ∈ Icc (0 : ℝ) (1 / 2)) :
    ‖(u : UnitAddCircle)‖ = u := by
  exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_of_nonneg h.1, abs_one]; exact h.2)).trans (abs_of_nonneg h.1)

private theorem run_tendsto {f : ℝ → ℝ} (hf : Continuous f)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => avg (f ∘ run q n)) atTop (𝓝 (q * f 0 + (1-q) * f 1)) := by
  have cont n := hf.comp (run_cont q n)
  have h0 := div_nonneg hq.1 zero_le_two
  have h1 := div_le_div_of_nonneg_right hq.2 zero_le_two
  have hi n (hn : 0 ≤ n) : (∫ u in (0:ℝ)..q/2, (f ∘ run q n) u) = q/2 * f 0 := by
    have he : EqOn (f ∘ run q n) (fun _ => f 0) (uIcc 0 (q/2)) := by
      rw [uIcc_of_le h0]
      intro u hu
      rw [Function.comp_apply, run, norm_pos_half ⟨hu.1, hu.2.trans h1⟩, max_eq_left
        (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hu.2)), min_eq_right zero_le_one]
    rw [integral_congr he, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have lim : Tendsto (fun n => ∫ u in q/2..1/2, (f ∘ run q n) u) atTop
      (𝓝 (∫ _ in q/2..1/2, f 1)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := (1 : ℝ))).bddAbove_image hf.norm.continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun n => (cont n).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
    · refine .of_forall fun n => .of_forall fun u _ => hC ⟨_, ?_, rfl⟩
      exact ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
    · rw [uIoc_of_le h1]
      refine .of_forall fun u hu => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 / (u - q/2))] with n hn
      have he := (div_le_iff₀ (sub_pos.mpr hu.1)).mp hn
      rw [Function.comp_apply, run, norm_pos_half ⟨h0.trans hu.1.le, hu.2⟩,
        min_eq_left (he.trans (le_max_right ..))]
  rw [intervalIntegral.integral_const, smul_eq_mul] at lim
  rw [show q * f 0 + (1-q) * f 1 = 2 * (q/2 * f 0 + (1/2-q/2) * f 1) by rarith]
  refine ((lim.const_add _).const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with n hn
  rw [avg_even (cont n) (fun u => congrArg f (run_even ..))
      (fun u => congrArg f (run_periodic _ _ u)),
    ← integral_add_adjacent_intervals ((cont n).intervalIntegrable 0 (q/2))
      ((cont n).intervalIntegrable _ _), hi n hn]

/-- Approximate a target mean pair lying on the segment from the origin
to the (common) default value. A hypothesis says we can get close to
the origin simultaneously. -/
private theorem loop {f : Bool → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ b, Continuous (f b)) (hg : Continuous g)
    (tiny : ∀ ε, 0 < ε → ∃ p, ∀ b, |f b p| < ε ∧ |g p| < ε)
    {r k q : ℝ} (matchK : ∀ b, f b r = k)
    (hq : q ∈ Icc (0 : ℝ) 1) {P : ℝ × ℝ → Prop}
    (target : ∀ᶠ z in 𝓝 (q * k, q * g r), P z) :
    ∃ l : ℝ → ℝ, Continuous l ∧ (∀ u, l (-u) = l u) ∧ Function.Periodic l 1 ∧
      ∀ b, P (avg (f b ∘ l), avg (g ∘ l)) := by
  let w (z : ℝ × ℝ) := (q * k + (1-q) * z.1, q * g r + (1-q) * z.2)
  have wt : Tendsto w (𝓝 (0, 0)) (𝓝 (q * k, q * g r)) := by
    have h : ContinuousAt w (0, 0) := by unfold w; fun_prop
    simpa only [ContinuousAt, w, mul_zero, add_zero] using h
  obtain ⟨ε, he, hw⟩ := Metric.eventually_nhds_iff.mp (wt.eventually target.eventually_nhds)
  obtain ⟨p, ht⟩ := tiny ε he
  let L (u : ℝ) := r + (p - r) * u
  have cL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have L₀ : L 0 = r := by simp [L]
  have L₁ : L 1 = p := by simp [L]
  let l n := L ∘ run q n
  have all : ∀ᶠ n in atTop, ∀ b, P (avg (f b ∘ l n), avg (g ∘ l n)) := by
    refine eventually_all.mpr fun b => ?_
    have ha := hw (y := (f b p, g p)) (by
      simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using ht b)
    apply ((run_tendsto ((hf b).comp cL) hq).prodMk_nhds
      (run_tendsto (hg.comp cL) hq)).eventually (p := P)
    simp only [Function.comp_apply, L₀, L₁, matchK]
    exact ha
  obtain ⟨n, hn⟩ := all.exists
  exact ⟨l n, cL.comp (run_cont ..), fun _ => congrArg L (run_even ..),
    fun u => congrArg L (run_periodic _ _ u), hn⟩

/-! ## Numerical windows -/

variable {a S : ℕ}

private theorem sharp_eventually {ι : Type*} {l : Filter ι} {κ k m : ℝ} {b : V 2}
    (h : Sharp a S κ b k m)
    {K R M : ι → ℝ} {B : ι → V 2}
    (hk : Tendsto K l (𝓝 κ)) (hb : Tendsto B l (𝓝 b))
    (hr : Tendsto R l (𝓝 k)) (hm : Tendsto M l (𝓝 m)) :
    ∀ᶠ i in l, Sharp a S (K i) (B i) (R i) (M i) := by
  have kp : κ ≠ 0 := h.pole.valid.κ_pos.ne'
  filter_upwards [
    (hk.prodMk_nhds (hb.prodMk_nhds tendsto_const_nhds)).eventually h.pole.valid.eventually,
    (hk.add ((hk.pow 2).const_mul _)).eventually_lt hr h.pole.k_lo,
    hr.eventually_lt (hk.add ((hk.pow 2).const_mul _)) h.pole.k_hi,
    (((hk.inv₀ kp).add_const _).sub_const _).abs.eventually (gt_mem_nhds h.plan),
    (hk.const_mul _).eventually_lt hm h.scale.1,
    hm.eventually_lt (hk.const_mul _) h.scale.2,
    (hk.const_mul _).eventually (gt_mem_nhds h.ma),
    (hk.const_mul _).eventually (gt_mem_nhds h.rear)] with i v lo hi p l u ma r
  exact ⟨⟨v, lo, hi⟩, p, ⟨l, u⟩, ma, r⟩

private def split (a : ℕ) := -(common a ^ 2 / 4)

private def ideal (S : ℕ) := (S - 0.7 : ℝ)⁻¹

private def liftSink (a S : ℕ) := 0.01 * ideal S / common a

private theorem two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private theorem valid (ha : 100 ≤ a) {κ : ℝ} (hk : 0 < κ) :
    Rates.Valid (κ, rates (split a) (common a * κ), 0) a := by
  let r : Rates := (κ, rates (split a) (common a * κ), 0)
  have w₀ : r.α 0 = common a - common a ^ 3 / 4 := by
    apply (div_eq_iff hk.ne').mpr
    change common a * κ * (1 + split a) = _
    rw [split]
    rarith
  have w₁ : r.α 1 = common a + common a ^ 3 / 4 := by
    apply (div_eq_iff hk.ne').mpr
    change common a * κ * (1 - split a) = _
    rw [split]
    rarith
  have hp := pow_pos (common_pos a) 3
  refine ⟨ha, hk, fun i => ?_, ?_⟩
  · change |r.α i - _| < _
    rcases two i with rfl | rfl
    · rw [w₀, abs_lt]; constructor <;> rarith [hp]
    · rw [w₁, abs_lt]; constructor <;> rarith [hp]
  · change _ < r.α 1 - r.α 0
    rw [w₁, w₀]
    rarith [hp]

private theorem sharp_ideal (ha : 100 ≤ a) (hS : 1000 < (S : ℝ)) :
    Sharp a S (ideal S) (rates (split a) (common a * ideal S))
      (ideal S + common a * ideal S * liftSink a S) (common a * ideal S) := by
  have hc := common_pos a
  have hden : 0 < (S : ℝ) - 0.7 := by darith [hS]
  have hs : 0 < (S : ℝ) := by rarith [hS]
  have hk : 0 < ideal S := inv_pos.mpr hden
  rw [show common a * ideal S * liftSink a S = 0.01 * ideal S ^ 2 by
    rw [liftSink]; field_simp]
  refine ⟨⟨valid ha hk, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · darith [sq_pos_of_pos hk]
  · darith [sq_pos_of_pos hk]
  · rw [ideal, inv_inv, abs_lt]
    constructor <;> darith [inv_pos.mpr hs]
  · darith [mul_pos hc hk]
  · rarith [mul_pos hc hk]
  · rw [ideal, ← div_eq_mul_inv, div_lt_div_iff₀ hden hs]
    darith [hS]
  · rw [ideal, ← div_eq_mul_inv, div_lt_div_iff₀ hden hs]
    darith [hS]

private theorem rates_cont (d : ℝ) : Continuous (rates d) := by
  refine continuous_pi fun i => ?_
  rcases two i with rfl | rfl <;> exact continuous_id.mul continuous_const

private theorem near_ideal (ha : 100 ≤ a) (hS : 1000 < (S : ℝ)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (ideal S, common a * ideal S),
      Sharp a S z.1 (rates (split a) z.2) (z.1 + z.2 * liftSink a S) z.2 :=
  sharp_eventually (sharp_ideal ha hS) continuous_fst.continuousAt
    ((rates_cont _).comp continuous_snd).continuousAt
    (continuous_fst.add (continuous_snd.mul continuous_const)).continuousAt
    continuous_snd.continuousAt

/-! ## Construction -/

private theorem cycle {K M : ℝ → ℝ} {d e : ℝ}
    (ha : 100 ≤ a)
    (hd : d ∈ Ioo (-0.1) 0) (he : e ∈ Ioo 0 0.1)
    (ck : Continuous K) (pk : Function.Periodic K 1)
    (cm : Continuous M) (pm : Function.Periodic M 1)
    (pK : ∀ u, 0 < K u) (pM : ∀ u, 0 < M u)
    (hM : ∀ u, M u < 1.5 * common a * K u)
    (hs : Sharp a S (avg K) (rates d (avg M)) (avg K + avg M * e) (avg M)) :
    Cycle a S ⟨K, fun u => rates d (M u), fun u => K u + M u * e, M⟩ := by
  have b0 (u) : 0 < rates d (M u) 0 := mul_pos (pM u) (by darith [hd.1])
  have gap (u) : rates d (M u) 0 < rates d (M u) 1 :=
    mul_lt_mul_of_pos_left (by rarith [hd.2]) (pM u)
  refine ⟨ck, pk, (rates_cont _).comp cm, fun u => congrArg (rates d) (pm u),
    ck.add (cm.mul continuous_const), ?_, cm, pm, pK, ?_, gap, ?_, ?_, ?_, ?_⟩
  · exact fun u => congrArg₂ (fun x y => x + y * e) (pk u) (pm u)
  · intro u i
    rcases two i with rfl | rfl
    · exact b0 u
    · exact (b0 u).trans (gap u)
  · intro u i
    have sink : rates d (M u) 1 < 2 * common a * K u := by
      change M u * (1 - d) < _
      have := mul_lt_mul_of_pos_left (show 1 - d < 4/3 by darith [hd.1]) (pM u)
      darith [hM u, this]
    rcases two i with rfl | rfl
    · exact (gap u).trans sink
    · exact sink
  · intro u
    have hc := mul_lt_mul_of_pos_right (common_small ha) (pK u)
    have h := mul_lt_mul_of_pos_left he.2 (pM u)
    change K u + M u * e ∈ Icc (K u) (1.05 * K u)
    exact ⟨le_add_of_nonneg_right (mul_pos (pM u) he.1).le,
      by darith [hM u, pK u, hc, h]⟩
  · intro u
    change M u ∈ Ioo 0 (2 * common a * K u)
    exact ⟨pM u, by darith [hM u, pM u]⟩
  · have bm : (fun i => avg (fun u => rates d (M u) i)) = rates d (avg M) := by
      funext i
      rcases two i with rfl | rfl
      · exact intervalIntegral.integral_mul_const _ _
      · exact intervalIntegral.integral_mul_const _ _
    have km : avg (fun u => K u + M u * e) = avg K + avg M * e := by
      rw [avg, intervalIntegral.integral_add (g := fun u => M u * e) (ck.intervalIntegrable _ _)
        ((cm.mul continuous_const).intervalIntegrable _ _),
        intervalIntegral.integral_mul_const]
      rfl
    dsimp only
    rwa [bm, km]

private theorem data {r k : ℝ}
    (cκ : ∀ b, Continuous (κ0 b)) (pκ : ∀ b p, 0 < κ0 b p)
    (tiny : ∀ ε, 0 < ε → ∃ p, ∀ b, κ0 b p < ε)
    (cc : ∀ b, Continuous (cost b)) (pm : ∀ p, 0 < maxAmp p)
    (ha : 100 ≤ a) (hμ : Amplitude κ0 cost maxAmp (common a) r k μ) :
    ∀ᶠ S in atTop, ∃ t : Schedule, ∀ b, t.Meets (κ0 b) (cost b) maxAmp a S := by
  -- K and μ as functions of the setting.
  have α := common_pos a
  let K b p := κ0 b p + μ p * cost b p
  have cK b : Continuous (K b) := (cκ b).add (hμ.continuous.mul (cc b))
  have lo b p : 0.99 * κ0 b p < K b p := by
    dsimp only [K]
    darith [pκ b p, (abs_lt.mp (hμ.cost_small b p)).1]
  have pK b p : 0 < K b p := (mul_pos (by norm_num) (pκ b p)).trans (lo b p)
  have slow b p : μ p < 1.5 * common a * K b p := by
    darith [hμ.rate b p, mul_lt_mul_of_pos_left (lo b p) α, hμ.pos p]
  have pk := (pK false r).trans_eq (hμ.exact false)
  have near ε (he : 0 < ε) : ∃ p, ∀ b, |K b p| < ε ∧ |μ p| < ε := by
    obtain ⟨p, ht⟩ := tiny _ (half_pos he)
    refine ⟨p, fun b => ⟨?_, ?_⟩⟩
    · rw [abs_of_pos (pK b p)]
      dsimp only [K]
      darith [he, ht b, (abs_lt.mp (hμ.cost_small b p)).2]
    · rw [abs_of_pos (hμ.pos p)]
      darith [he, ht b, hμ.rate b p, mul_lt_mul_of_pos_right (common_small ha) (pκ b p)]
  -- Choose S large.
  have hi : Tendsto ideal atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hd : split a ∈ Ioo (-0.1) 0 := by
    unfold split
    exact ⟨by darith [sq_common_small ha, common_small ha],
      by rarith [sq_pos_of_pos α]⟩
  filter_upwards [hi.eventually (gt_mem_nhds pk), hi.eventually (gt_mem_nhds α),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1000 : ℝ))] with S h₀ hα hS
  have i_pos : 0 < ideal S := inv_pos.mpr (by darith [hS])
  have he : liftSink a S ∈ Ioo 0 0.1 := by
    refine ⟨div_pos (mul_pos (by norm_num) i_pos) α, (div_lt_iff₀ α).mpr ?_⟩
    darith [α, hα]
  -- Plateaux fraction and target.
  let q := ideal S / k
  have hq : q ∈ Icc 0 1 :=
    ⟨(div_pos i_pos pk).le, (div_lt_one pk).mpr h₀ |>.le⟩
  have qK : q * k = ideal S := div_mul_cancel₀ _ pk.ne'
  have qμ : q * μ r = common a * ideal S := by rw [hμ.ratio, mul_left_comm, qK]
  have t := near_ideal ha hS
  rw [← qμ, ← qK] at t
  obtain ⟨l, cl, el, pl, hs⟩ := loop cK hμ.continuous near hμ.exact hq t
  have sq p := Real.sq_sqrt (hμ.pos p).le
  refine ⟨⟨l, split a, liftSink a S, fun p => √(μ p)⟩, fun b =>
    ⟨cl, el, pl, hμ.continuous.sqrt, fun p => ?_, ?_, ?_, fun p => ?_, ?_⟩⟩
  · exact ⟨Real.sqrt_pos_of_pos (hμ.pos p), (Real.sqrt_lt' (pm p)).mpr (hμ.small p)⟩
  · exact abs_lt.mpr ⟨hd.1, hd.2.trans (by norm_num)⟩
  · exact (abs_of_pos he.1).trans_lt he.2
  · simpa only [sq] using hμ.cost_small b p
  · simp only [Schedule.band, sq]
    exact cycle ha hd he ((cK b).comp cl) (fun u => congrArg (K b) (pl u))
      (hμ.continuous.comp cl) (fun u => congrArg μ (pl u))
      (fun u => pK b (l u)) (fun u => hμ.pos (l u)) (fun u => slow b (l u)) (hs b)

/-- One schedule for a pair that can both get small, with crossing.
(Or the pair already has coincident values and costs at some setting.) -/
theorem schedule_pair
    (cκ : ∀ b, Continuous (κ0 b)) (pκ : ∀ b p, 0 < κ0 b p)
    (tiny : ∀ ε, 0 < ε → ∃ p, ∀ b, κ0 b p < ε)
    (cc : ∀ b, Continuous (cost b))
    (sign : ∀ b, ∃ p, κ0 b p < κ0 (!b) p ∨
      κ0 b p = κ0 (!b) p ∧ cost b p = cost (!b) p)
    (cm : Continuous maxAmp) (pm : ∀ p, 0 < maxAmp p) :
    ∀ᶠ a in atTop, ∀ᶠ S in atTop, ∃ t : Schedule, ∀ b, t.Meets (κ0 b) (cost b) maxAmp a S := by
  filter_upwards [eventually_ge_atTop 100, amplitude cκ pκ cc sign cm pm]
    with a ha ⟨r, k, μ, hμ⟩
  exact data cκ pκ tiny cc pm ha hμ

end

variable {κ0 cost maxAmp : ℝ → ℝ}

/-- After the regularity and station constructions, we can choose a
schedule for all sufficiently large a, then all sufficiently large S.
The only smallness requirement on exponents here is that there is
no global positive lower bound on the original exponent. -/
theorem schedule
    (cκ : Continuous κ0) (pκ : ∀ p, 0 < κ0 p)
    (tiny : ∀ ε, 0 < ε → ∃ p ≥ 0, κ0 p < ε)
    (cc : Continuous cost) (cm : Continuous maxAmp) (pm : ∀ p, 0 < maxAmp p) :
    ∀ᶠ a in atTop, ∀ᶠ S in atTop, ∃ t : Schedule, t.Meets κ0 cost maxAmp a S := by
  have small ε (he : 0 < ε) : ∃ p, ∀ _ : Bool, κ0 p < ε := by
    obtain ⟨p, _, h⟩ := tiny ε he
    exact ⟨p, fun _ => h⟩
  filter_upwards [schedule_pair (κ0 := fun _ => κ0) (cost := fun _ => cost)
    (fun _ => cκ) (fun _ => pκ) small (fun _ => cc)
    (fun _ => ⟨0, .inr ⟨rfl, rfl⟩⟩) cm pm] with a ha
  filter_upwards [ha] with S ⟨t, ht⟩
  exact ⟨t, ht false⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Tempo
