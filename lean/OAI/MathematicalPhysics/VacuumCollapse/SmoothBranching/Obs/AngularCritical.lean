module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularDeviations
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.PSeries

/-!
# Finer pressure, deviations and the critical moment

Consequences of the first-arrival theorem, through Ao2.4, also for
reflection. In particular, the partition-sum formula (Ao-sum)
uses the sharper of the two profile estimates and gives information
even at criticality, when the linear parts cancel at *all* depths.

`Experiment` packages a setting for the results: an allowed script,
arrival laws, a detector and an angular survey; equipped also with
the two-gain and depth data witnessing the profile (`Passage`).
There is no extra hypothesis on this witness. For ordinary area
one can use any `Crease` in the role of the log tail penalty; in
particular one can use actual log determinants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

noncomputable section

open scoped RealArith

open Set Filter Real Asymptotics Readings MeasureTheory
open scoped Topology

local notation "soon" => 𝓝[>] (0 : ℝ)

/-! ## Log sum of exponentials, with a uniform bound by the last
term in the case of strictly positive limiting slope -/

section

@[expose] public def logSum (v : ℕ → ℝ) (n : ℕ) :=
  log (∑ i ∈ Finset.range (n+1), exp (v i))

lemma sum_pos (v : ℕ → ℝ) (n : ℕ) :
    0 < ∑ i ∈ Finset.range (n+1), exp (v i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩

lemma exp_logSum (v : ℕ → ℝ) (n : ℕ) :
    exp (logSum v n) = ∑ i ∈ Finset.range (n+1), exp (v i) :=
  exp_log (sum_pos _ _)

public lemma le_logSum {v : ℕ → ℝ} {i n : ℕ} (h : i ≤ n) :
    v i ≤ logSum v n := by
  rw [← exp_le_exp, exp_logSum]
  exact Finset.single_le_sum (f := fun i => exp (v i)) (fun _ _ => (exp_pos _).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

public lemma logSum_le {v : ℕ → ℝ} {n : ℕ} {b : ℝ} (h : ∀ i ≤ n, v i ≤ b) :
    logSum v n ≤ log (n+1) + b := by
  rw [← exp_le_exp, exp_logSum, exp_add, exp_log (by positivity)]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    using Finset.sum_le_sum (fun i (hi : i ∈ Finset.range (n+1)) =>
      exp_le_exp.mpr (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

public lemma logSum_diff {u v : ℕ → ℝ} {n : ℕ} {b : ℝ} (h : ∀ i ≤ n, |u i - v i| ≤ b) :
    |logSum u n - logSum v n| ≤ b := by
  have aux {x y : ℕ → ℝ} (he : ∀ i ≤ n, x i ≤ y i + b) : logSum x n ≤ logSum y n + b := by
    rw [← exp_le_exp, exp_add, exp_logSum, exp_logSum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [← exp_add, exp_le_exp]
      exact he i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [abs_sub_le_iff]
  constructor <;> apply sub_le_iff_le_add'.mpr <;> apply aux <;> intro i hi <;>
    obtain ⟨l,r⟩ := abs_le.mp (h i hi)
  · rarith [r]
  · rarith [l]

lemma upper_all {v : ℕ → ℝ} {c : ℝ} (h : ∀ᶠ n in atTop, v n ≤ c) :
    ∃ C : ℝ, ∀ n, v n ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨max c (logSum v N), fun n => ?_⟩
  rcases le_total N n with hn|hn
  · exact le_max_of_le_left (hN n hn)
  · exact le_max_of_le_right (le_logSum hn)

public lemma logSum_drift {v : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n => v (n+1) - v n) atTop (𝓝 a)) :
    ∃ C, ∀ n, |logSum v n - v n| ≤ C := by
  obtain ⟨b,bp,ba⟩ := exists_between ha
  have drop : 0 < 1 - exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos bp))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (le_mem_nhds ba))
  let K := max (1 / (1 - exp (-b))) (exp (logSum v N - v N))
  have ok (n) : exp (logSum v n - v n) ≤ K ↔ |logSum v n - v n| ≤ log K := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_logSum le_rfl)), le_log_iff_exp_le (by
      exact (exp_pos _).trans_le (le_max_right ..))]
  apply upper_all (c := log K)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← ok]
  induction n, hn using Nat.le_induction with
  | base => exact le_max_right ..
  | succ n hn ih =>
    rw [exp_sub, exp_logSum, Finset.sum_range_succ, ← exp_logSum, add_div,
      div_self (exp_pos _).ne', ← exp_sub]
    have hstep : b ≤ v (n+1) - v n := hN n hn
    calc
      _ ≤ exp ((logSum v n - v n) + -b) + 1 :=
        add_le_add_left (exp_le_exp.mpr (by rarith [hstep])) _
      _ ≤ K := by
        rw [exp_add]
        have : 1 ≤ K * (1 - exp (-b)) := (div_le_iff₀ drop).mp (le_max_left ..)
        rarith [this, ih * (exp_pos _ : 0 < exp (-b))]
end

public structure Experiment where
  f : Firmware
  scr : Script
  w : Dials
  scar : Angle
  τ : Bool → ℝ → ℝ
  sky : Angle → Trace
  watchers : Angle → Set Trace
  fw : f.Valid
  allow : f.Allows scr
  arrival : ArrivalLaw f scr w scar τ sky watchers
  U : ℕ → ℝ
  W : ℕ → ℝ
  depth : Angle → ℕ∞
  passage : Passage f scr w scar τ sky watchers U W depth
  μ : Measure Angle
  q : ℝ
  detector : Detector w scar μ q
  Y : ℝ → Angle → Readout
  survey : Surveys sky μ Y

namespace Experiment
variable (e : Experiment)

@[expose] public section

def count (s : ℝ) : ℕ := ⌊e.τ false s / e.w.T⌋₊

def reaches (m : ℕ) : Set Angle := {θ | (m : ℕ∞) ≤ e.depth θ}

/-- Negative log tail probability (if early depth levels are defined
ambiguously, uses outer measure — immaterial). -/
def penalty (m : ℕ) := -log (e.μ.real (e.reaches m))

def H (r : ℝ) (m : ℕ) := r * (e.W m - e.U m)

def total (p : Readout) := ∑ i, p i

def moment (p : Readout) (s : ℝ) := log (mass e.μ p e.Y s)

lemma stats : Statistics e.f e.scr e.w e.scar e.μ e.q e.Y :=
  e.arrival.statistics _ _ _ e.detector e.survey

end

lemma valid : e.w.Valid e.f := e.arrival.valid

lemma prob : IsProbabilityMeasure e.μ := e.detector.prob
attribute [local instance] prob

lemma reaches_add (m) : e.reaches (m+1) = deep e.depth m := by
  ext x
  change _ ≤ e.depth x ↔ _ < e.depth x
  simp only [Nat.cast_add, Nat.cast_one]
  exact ENat.natCast_add_one_le_iff

public lemma positive : 0 < e.q :=
  (e.passage.cost.detector_tail e.valid e.detector).1

public lemma reached_pos (m) : 0 < e.μ.real (e.reaches m) := by
  obtain ⟨n, pos, mn⟩ := ((e.passage.cost.detector_tail e.valid e.detector).2.pos.and
    (eventually_ge_atTop m)).exists
  exact pos.trans_le (measureReal_mono (fun _ h => (ENat.natCast_le_natCast.mpr mn).trans h.le))

lemma increment (r : ℝ) :
    Tendsto (fun n => e.H r (n+1) - e.H r n) atTop (𝓝 (r * e.w.charge)) := by
  have h := e.passage.gains.sink.sub e.passage.src_limit
  rw [sub_zero] at h
  exact (h.const_mul r).congr (fun n => by unfold H; rarith)

/-! ## The partition sum

Use a pointwise pool of contributions for each possible depth, over
those directions reaching at least that depth. This pool is comparable
to just exp H of the clipped depth, since H has positive drift. We can
then use the sharper of the two transit bounds.
-/

def contribution (r : ℝ) (m : ℕ) (θ : Angle) :=
  (toMeasurable e.μ (e.reaches m)).indicator (fun _ => exp (e.H r m)) θ

lemma nonneg (r : ℝ) (m : ℕ) (θ : Angle) : 0 ≤ e.contribution r m θ :=
  indicator_nonneg (fun _ _ => (exp_pos _).le) _

def pool (r : ℝ) (n : ℕ) (θ : Angle) :=
  ∑ m ∈ Finset.range (n+1), e.contribution r m θ

lemma contribution_int (r m) : Integrable (e.contribution r m) e.μ :=
  (integrable_const _).indicator (measurableSet_toMeasurable ..)

lemma pool_int (r n) : Integrable (e.pool r n) e.μ :=
  integrable_finsetSum _ (fun _ _ => e.contribution_int ..)

lemma pool_integral (r n) :
    ∫ θ, e.pool r n θ ∂e.μ = exp (logSum (e.H r - e.penalty) n) := by
  simp only [pool, exp_logSum, integral_finsetSum _ (fun m _ => e.contribution_int r m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [contribution, Pi.sub_apply, penalty, sub_neg_eq_add, exp_add, exp_log (e.reached_pos m)]
  rw [integral_indicator (measurableSet_toMeasurable ..), setIntegral_const, Measure.real,
    measure_toMeasurable, smul_eq_mul, mul_comm]
  rfl

lemma pool_lower (r n θ) :
    exp (e.H r (clip (e.depth θ) n)) ≤ e.pool r n θ := by
  let i := clip (e.depth θ) n
  have h : θ ∈ e.reaches i := (clip_val ..).le.trans (min_le_left ..)
  have eq : e.contribution r i θ = exp (e.H r i) :=
    indicator_of_mem (subset_toMeasurable _ _ h) _
  exact eq.ge.trans (Finset.single_le_sum (fun m _ => e.nonneg r m θ)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (clip_le ..))))

lemma pool_upper {r} (hr : 0 < r) :
    ∃ C, ∀ n, ∀ᵐ θ ∂e.μ, e.pool r n θ ≤ exp (e.H r (clip (e.depth θ) n) + C) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp e.passage.cost.closed
  obtain ⟨A,d⟩ := logSum_drift (mul_pos hr e.valid.charge_pos) (e.increment r)
  obtain ⟨K,b⟩ : ∃ K, ∀ i, e.H r (max i L) - e.H r i ≤ K := by
    apply upper_all (c := 0)
    filter_upwards [eventually_ge_atTop L] with i hi
    rw [max_eq_left hi, sub_self]
  refine ⟨K+A, fun n => ?_⟩
  have ae (m) (long : L < m) : toMeasurable e.μ (e.reaches m) =ᵐ[e.μ] e.reaches m := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), reaches_add]
    exact (hL _ (by omega)).measurableSet.nullMeasurableSet.toMeasurable_ae_eq
  filter_upwards [ae_all_iff.mpr (fun m : Ioi L => (ae m.val m.property).mem_iff)]
    with θ ht
  classical
  let i := clip (e.depth θ) n
  refine le_trans (b := exp (logSum (e.H r) (max i L))) ?_
    (exp_le_exp.mpr (by change _ ≤ e.H r i + _; rarith [b i, (abs_le.mp (d (max i L))).2]))
  simp only [pool, contribution, indicator_apply, exp_logSum]
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (exp_pos _).le)
  intro m hm
  obtain ⟨mem, reach⟩ := Finset.mem_filter.mp hm
  rw [Finset.mem_range, Nat.lt_succ_iff] at mem ⊢
  obtain short|long := le_or_gt m L
  · exact le_max_of_le_right short
  refine le_max_of_le_left (ENat.natCast_le_natCast.mp ?_)
  rw [show i = clip _ _ from rfl, clip_val]
  apply le_min _ (ENat.natCast_le_natCast.mpr mem)
  exact (ht ⟨m,long⟩).mp reach

/-- The partition-sum formula. -/
public theorem critical_bill (p) (hp : 0 < total p) :
    (fun s => e.moment p s - (total p * e.U (e.count s) +
      logSum (e.H (total p) - e.penalty) (e.count s))) =O[soon] noise := by
  obtain ⟨K, upper⟩ := e.pool_upper hp
  obtain ⟨C, transit⟩ := e.passage.sky_transit
  let D := (∑ i, |p i|) * C
  apply makeO (D+1)
  filter_upwards [e.survey, transit, e.stats.mass_pos p,
    noise_top.eventually (eventually_ge_atTop K), noise_pos] with s read t pos big small
  let n := e.count s
  let base := total p * e.U n
  let score θ := ∑ i, p i * e.Y s θ i
  let bump θ := e.H (total p) (clip (e.depth θ) n)
  have sharp (θ) : |score θ - (base + bump θ)| ≤ D * noise s := by
    have eq : base + bump θ = total p * profile e.U e.W (e.depth θ) n := by
      unfold base bump H profile
      rarith
    unfold score D
    rw [eq, total, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (t θ i _ (read.2 θ i)).1 (abs_nonneg _)
  have tint : Integrable (tilt p e.Y s) e.μ := by
    by_contra h
    exact pos.ne' (integral_undef h)
  rw [abs_sub_le_iff]
  let err := (D+1) * noise s
  let bill := logSum (e.H (total p) - e.penalty) n
  change e.moment p s - (base + bill) ≤ err ∧ base + bill - e.moment p s ≤ err
  constructor
  · suffices e.moment p s ≤ base + err + bill by rarith [this]
    unfold bill
    rw [moment, log_le_iff_le_exp pos, exp_add, ← e.pool_integral, ← integral_const_mul]
    refine integral_mono tint ((e.pool_int ..).const_mul _) fun θ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (e.pool_lower ..) (exp_pos _).le)
    change exp (score θ) ≤ _ * exp (bump θ)
    rw [← exp_add, exp_le_exp]
    unfold err
    rarith [(abs_le.mp (sharp θ)).2, small]
  · suffices base - err + bill ≤ e.moment p s by rarith [this]
    unfold bill
    rw [moment, le_log_iff_exp_le pos, exp_add, ← e.pool_integral, ← integral_const_mul]
    refine integral_mono_ae ((e.pool_int ..).const_mul _) tint ?_
    filter_upwards [upper n] with θ high
    refine (mul_le_mul_of_nonneg_left high (exp_pos _).le).trans ?_
    change _ * exp (bump θ + _) ≤ exp (score θ)
    rw [← exp_add, exp_le_exp]
    unfold err
    rarith [(abs_le.mp (sharp θ)).1, big]

lemma bounded_noise {g : ℝ → ℝ} {C} (h : ∀ s, |g s| ≤ C) :
    g =O[soon] noise := by
  apply makeO 1
  filter_upwards [noise_top.eventually (eventually_ge_atTop C)] with s hs
  rw [one_mul]
  exact (h s).trans hs

section Area
variable {B : ℕ → ℝ} (ha : e.μ = area) (crease : Crease e.w e.depth B)
include ha crease

/-- Bounded cost of replacing round area penalty by a crease proxy,
e.g. the actual log-determinant sum. -/
public lemma bounded_penalty : ∃ K, ∀ m, |B m - e.penalty m| ≤ K := by
  obtain ⟨c,C,cp,tail⟩ := crease.tail
  let d := |e.w.beta * e.w.T| + 1
  have aux : ∀ᶠ m in atTop, |B (m+1) - e.penalty (m+1)| ≤ d + max (-log c) (log C) := by
    have step := crease.step.abs.eventually (ge_mem_nhds (lt_add_one _))
    filter_upwards [step, tail] with m hm area
    rw [← ha, ← e.reaches_add] at area
    have hp := e.reached_pos (m+1)
    have lo := log_le_log cp area.1
    have hi := log_le_log (cp.trans_le area.1) area.2
    rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at lo hi
    refine (abs_sub_le ..).trans (add_le_add (show |B (m+1)-B m| ≤ d from hm) ?_)
    rw [penalty, sub_neg_eq_add, abs_le']
    exact ⟨hi.trans (le_max_right ..), (neg_le_neg lo).trans (le_max_left ..)⟩
  apply upper_all
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually aux, eventually_ge_atTop 1]
    with n hn h
  rw [Nat.sub_add_cancel h] at hn
  exact hn

public theorem area_bill (p) (hp : 0 < total p) :
    (fun s => e.moment p s - (total p * e.U (e.count s) +
      logSum (e.H (total p) - B) (e.count s))) =O[soon] noise := by
  obtain ⟨K,hK⟩ := e.bounded_penalty ha crease
  have diff (s) : |logSum (e.H (total p) - e.penalty) (e.count s) -
      logSum (e.H (total p) - B) (e.count s)| ≤ K := by
    refine logSum_diff (fun m _ => ?_)
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left]
    exact hK m
  exact ((e.critical_bill p hp).add (bounded_noise diff)).congr_left (fun s => by rarith)

/-- Strictly above threshold for area: the final term dominates
in the partition sum. -/
public theorem area_above (p) (hp : e.w.q < total p) :
    (fun s => e.moment p s - (total p * e.W (e.count s) - B (e.count s))) =O[soon] noise := by
  have pos : 0 < total p * e.w.charge - e.w.beta * e.w.T := by
    unfold Dials.charge
    rarith [((div_lt_iff₀ e.valid.chi_pos).mp hp) * e.valid.T_pos]
  have drift : Tendsto
      (fun m => (e.H (total p) - B) (m+1) - (e.H (total p) - B) m) atTop
      (𝓝 (total p * e.w.charge - e.w.beta * e.w.T)) :=
    ((e.increment _).sub crease.step).congr (fun m => by simp only [Pi.sub_apply]; rarith)
  obtain ⟨K,hK⟩ := logSum_drift pos drift
  refine ((e.area_bill ha crease p (e.valid.q_range.1.trans hp)).add
    (bounded_noise (fun s => hK (e.count s)))).congr_left fun s => ?_
  simp only [H, Pi.sub_apply]
  rarith

end Area

/-! ## A sufficient extra hypothesis for critical reading -/

def path : Path e.f e.scr e.w :=
  ⟨e.U, e.W, e.τ, e.fw, e.allow, e.valid, e.passage.gains, e.arrival.clocks⟩

lemma root_bound (n : ℕ) (hn : 1 < (n : ℝ)) : √(n:ℝ) ≤ rootErr n * n := by
  have p := zero_lt_one.trans hn
  unfold rootErr rr
  calc
    _ = √(1 / (n:ℝ)) * n := by
      rw [one_div, sqrt_inv, eq_inv_mul_iff_mul_eq₀ (sqrt_pos.mpr p).ne',
        mul_self_sqrt p.le]
    _ ≤ _ := by
      have loss : max (log (log n)) 1 ≤ (n:ℝ) :=
        max_le ((log_le_self (log_pos hn).le).trans (log_le_self p.le)) hn.le
      exact mul_le_mul_of_nonneg_right
        (sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) loss)) p.le

lemma u_growth (c : ℝ) : ∀ᶠ n : ℕ in atTop, c * log n < e.U n := by
  obtain ⟨a, ha, cone⟩ := e.path.growth
  obtain ⟨m,hm⟩ := cone.exists
  have loss : (fun x => c * log x - e.U m) =o[atTop] sqrt := by
    have h := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)
    have h' : log =o[atTop] sqrt :=
      h.congr_right (fun x => (sqrt_eq_rpow x).symm)
    exact (h'.const_mul_left c).sub (isLittleO_const_left.mpr
      (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_sqrt_atTop)))
  have small := uno loss (tendsto_sqrt_atTop.eventually (eventually_gt_atTop 0))
    (show 0 < a/4 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small, eventually_ge_atTop m,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max 1 (2*(m:ℝ))))]
    with n err mn large
  have short := (abs_le.mp err).2
  obtain ⟨high,high'⟩ := max_lt_iff.mp large
  have up := hm n mn 0
  unfold Path.stair profile at up
  rw [clip_sat (show (0:ℕ∞) ≤ n from bot_le), clip_sat (δ := 0) bot_le] at up
  unfold path at up
  dsimp only at up
  have sq := sqrt_nonneg (n:ℝ)
  rarith [up, short, ha * root_bound n high, ha * rootErr_pos n * high', ha * sq]

/-- The sufficient condition at equality in Ao2.4 actually makes
the *sum* bounded, thanks to source growth. -/
public lemma critical_bounded
    (small : (fun m => e.q * e.W m - e.penalty m) =o[atTop] e.U) :
    ∃ K, ∀ n, |logSum (e.H e.q - e.penalty) n| ≤ K := by
  let v := e.H e.q - e.penalty
  have summable : Summable (fun m => exp (v m)) := by
    refine (summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1)).of_norm_bounded_eventually_nat ?_
    have pos : ∀ᶠ n in atTop, 0 < e.U n := by
      simpa only [zero_mul] using e.u_growth 0
    filter_upwards [uno small pos (half_pos e.positive), e.u_growth (4 / e.q),
      eventually_gt_atTop 0] with m below high mp
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _),
      rpow_def_of_pos (Nat.cast_pos.mpr mp), exp_le_exp]
    rw [div_mul_eq_mul_div, div_lt_iff₀ e.positive] at high
    change e.q * (e.W m - e.U m) - e.penalty m ≤ _
    rarith [(abs_le.mp below).2, high]
  let b := log (∑' m, exp (v m))
  refine ⟨max b (-(v 0)), fun n => abs_le'.mpr ⟨le_max_of_le_left ?_,
    le_max_of_le_right (neg_le_neg (le_logSum (Nat.zero_le _)))⟩⟩
  exact log_le_log (sum_pos _ _) (summable.sum_le_tsum _ (fun _ _ => (exp_pos _).le))

public lemma source_baseline :
    (fun s => e.U (e.count s) - baseline e.f e.scr e.w s) =O[soon] coarse :=
  e.path.u_base (e.path.counts false) e.path.seam_snap

/-- Subcritical law also at equality under the stated sufficient
extra condition. -/
public theorem critical_equal
    (small : (fun m => e.q * e.W m - e.penalty m) =o[atTop] e.U)
    (p) (hp : total p = e.q) :
    (fun s => e.moment p s - e.q * e.U (e.count s)) =O[soon] noise ∧
    TypicalLaw e.f e.scr e.w (fun s => e.moment p s / e.q) := by
  have bill := e.critical_bill p (hp.symm ▸ e.positive)
  rw [hp] at bill
  obtain ⟨K,hK⟩ := e.critical_bounded small
  have sharp : (fun s => e.moment p s - e.q * e.U (e.count s)) =O[soon] noise :=
    (bill.add (bounded_noise (fun s => hK (e.count s)))).congr_left (fun _ => by rarith)
  refine ⟨sharp, Playback.typicalLaw e.fw e.allow e.valid ?_⟩
  refine (((sharp.trans noise_coarse.isBigO).const_mul_left e.q⁻¹).add
    e.source_baseline).congr_left (fun s => ?_)
  rw [Pi.sub_apply, div_eq_mul_inv]
  rarith [inv_mul_cancel₀ e.positive.ne' * (e.U (e.count s))]

/-- The replacement of U by Z through all billed terms. This
suffices in the partition-sum formula since logSum is 1-Lipschitz
in sup (`logSum_diff`). -/
public lemma source_replace : ∃ C > 0, ∀ᶠ s in soon, ∀ m ≤ e.count s,
    |e.U m - Z e.w.cal e.scr (m * e.w.T)| ≤ C * coarse s :=
  e.path.up_to (e.path.counts false)

/-- Before scaling to X: all ordinary readings are centered at the
same source term with an O(noise) error. -/
public lemma ordinary {θ tr i y} (ne : θ ≠ e.scar)
    (ht : tr = e.sky θ ∨ tr ∈ e.watchers θ) (read : tr.ReadsY i y) :
    (fun s => y s - e.U (e.count s)) =O[soon] noise := by
  obtain ⟨C,h⟩ : ∃ C, ∀ᶠ s in soon,
      TransitAt e.f e.scr e.w (e.τ false) e.U e.W (e.depth θ) tr C s := by
    rcases ht with rfl|obs
    · obtain ⟨C,t⟩ := e.passage.sky_transit
      exact ⟨C,t.mono fun _ h => h θ⟩
    · exact e.passage.watch_transit θ tr obs
  let d := (e.depth θ).toNat
  have depth : e.depth θ ≤ d :=
    (ENat.natCast_toNat ((e.passage.cost.top_iff θ).not.mpr ne)).ge
  apply makeO (C+1)
  filter_upwards [h, read, (e.path.counts false).nat.eventually (eventually_ge_atTop d),
    noise_top.eventually (eventually_ge_atTop |e.W d - e.U d|)] with s transit mem high hs
  have b := (transit i _ mem).1
  change d ≤ e.count s at high
  change |y s - profile _ _ _ (e.count s)| ≤ _ at b
  rw [profile, clip_sat (depth.trans (ENat.natCast_le_natCast.mpr high))] at b
  rw [add_mul, one_mul]
  refine (abs_sub_le ..).trans (add_le_add b ?_)
  rw [add_sub_assoc, add_sub_cancel_left]
  exact hs

lemma survey_reads (η i) : (e.sky η).ReadsY i (fun s => e.Y s η i) :=
  e.survey.mono (fun _ h => h.2 η i)

lemma ordinary_angle : ∃ η, η ≠ e.scar := by
  have h : ∀ᵐ η ∂area, η ≠ e.scar := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using e.arrival.scar_null
  exact h.exists

public lemma subcritical (p) (hp : total p < e.q) :
    (fun s => e.moment p s - total p * e.U (e.count s)) =O[soon] noise := by
  obtain ⟨η,h⟩ := e.ordinary_angle
  have a := e.ordinary h (.inl rfl) (e.survey_reads η default)
  exact ((e.stats.sharp p hp η h default).add (a.const_mul_left (total p))).congr_left
    (fun s => by unfold total moment; rarith)

end Experiment

/-! ## Restoring or changing the center -/

/-- Stability of the deviations law under a vanishing translation,
along any subfilter, for the good diagonal rate. -/
public lemma Readings.Deviations.recenter {μ : Measure Angle} [IsFiniteMeasure μ] {q D R z}
    {l l' : Filter ℝ} (h : Deviations μ q D R z l) (h' : l' ≤ l)
    {d : ℝ → Readout} (hd : Tendsto d l' (𝓝 0))
    {z' : ℝ → Angle → Readout} (eq : ∀ s θ, z' s θ = z s θ + d s) :
    Deviations μ q D R z' l' := by
  -- Uniform open slack on a compact set.
  have tube {U K : Set Readout} (o : IsOpen U) (k : IsCompact K) (sub : K ⊆ U) :
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ᶠ s in l', (z s) ⁻¹' V ⊆ (z' s) ⁻¹' U := by
    have st : K ×ˢ {0} ⊆ (fun t : Readout × Readout => t.1 + t.2) ⁻¹' U := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      change y = 0 at hy
      change x+y ∈ U
      rw [hy, add_zero]
      exact sub hx
    obtain ⟨V,W,v,w,i,j,b⟩ :=
      generalized_tube_lemma k isCompact_singleton (o.preimage continuous_add) st
    refine ⟨V,v,i,?_⟩
    filter_upwards [hd.eventually (w.mem_nhds (j rfl))] with s hs θ hθ
    rw [mem_preimage, eq]
    exact b (mk_mem_prod hθ hs)
  refine ⟨h.good, ?_, ?_⟩
  · intro C c r hr
    obtain ⟨V,o,i,t⟩ := tube c.isOpen_compl (h.good r) (by
      rintro _ ⟨x, ⟨hx,le⟩, rfl⟩ bad
      exact le.not_gt (hr x hx bad))
    have bound := h.upper _ o.isClosed_compl r
      (fun x hx miss => lt_of_not_ge (fun le => miss (i ⟨x,⟨hx,le⟩,rfl⟩)))
    filter_upwards [bound.filter_mono h', t] with s b sub
    exact (measureReal_mono (fun _ a ok => sub ok a)).trans b
  · rintro U u r ⟨x,hx,xin,lt⟩
    obtain ⟨V,o,i,t⟩ := tube u isCompact_singleton (singleton_subset_iff.mpr xin)
    have bound := h.lower _ o r ⟨x,hx,i rfl,lt⟩
    filter_upwards [bound.filter_mono h', t] with s b sub
    exact b.trans (measureReal_mono sub)

namespace Experiment
attribute [local instance] prob
variable (e : Experiment)

/-- Centering at U, any fixed ordinary reading (use `ordinary` and
`Midscale.above`), or the baseline (if coarse is little-oh of R;
use `source_baseline`). -/
public theorem recenter {R} (m : Midscale R) {b : ℝ → ℝ}
    (h : (fun s => e.U (e.count s) - b s) =o[soon] R) :
    Deviations e.μ e.q (Ici 0) R (fun s θ i => (e.Y s θ i - b s) / R s) := by
  obtain ⟨η,good⟩ := e.ordinary_angle
  refine ((e.stats.centered _ good).deviations _ m).recenter le_rfl
    (d := fun s i => (e.Y s η i - b s)/R s) ?_ ?_
  · refine tendsto_pi_nhds.mpr fun i => ?_
    have t := e.ordinary good (.inl rfl) (e.survey_reads η i)
    have sm := ((t.trans_isLittleO m.above).add h).congr_left
      (fun s => sub_add_sub_cancel ..)
    exact sm.tendsto_div_nhds_zero
  · intro s θ
    funext i
    rw [Pi.add_apply, ← add_div, sub_add_sub_cancel]

/-- Restores on any subfilter with baseline limit v. This includes
any sequence with limit v on one ordinary reading, by synchronization.
We state LDP for X-v; translating the test sets gives that for X with
shifted rate. -/
public theorem restore {v} {l : Filter ℝ} (hl : l ≤ soon)
    (hv : Tendsto (fine (baseline e.f e.scr e.w)) l (𝓝 v)) :
    Deviations e.μ e.q (Ici 0) typical (fun s θ i => e.Y s θ i / typical s - v) l := by
  have center := e.recenter typical_mid
    (e.source_baseline.trans_isLittleO coarse_typical)
  refine center.recenter hl (d := fun s _ => fine (baseline e.f e.scr e.w) s - v)
    (tendsto_pi_nhds.mpr fun _ => ?_) ?_
  · simpa only [sub_self, Pi.zero_apply] using hv.sub_const v
  · intro s θ
    funext i
    rw [Pi.add_apply, sub_div, fine, sub_add_sub_cancel]

/-- Finer pressure on a subfilter with restored center. -/
public theorem fine_below {v} {l : Filter ℝ} (hl : l ≤ soon)
    (hv : Tendsto (fine (baseline e.f e.scr e.w)) l (𝓝 v))
    (p) (hp : total p < e.q) :
    Tendsto (fun s => e.moment p s / typical s) l (𝓝 (total p * v)) := by
  have err := (e.subcritical p hp).trans_isLittleO noise_typical
  have u := e.source_baseline.trans_isLittleO coarse_typical
  have tu := hv.add (u.tendsto_div_nhds_zero.mono_left hl)
  have sum := (tu.const_mul (total p)).add (err.tendsto_div_nhds_zero.mono_left hl)
  rw [add_zero, add_zero] at sum
  exact sum.congr (fun _ => by rw [fine, ← add_div, mul_div_assoc', ← add_div]; congr 1; rarith)

public theorem fine_above (p) (hp : e.q < total p) :
    Tendsto (fun s => e.moment p s / typical s) soon atTop := by
  have shape : Tendsto (fun s => typical s / speed s) soon (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨typical_speed.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [typical_pos, speed_pos] with s h g using div_pos h g
  have t := (e.stats.pressure p).pos_mul_atTop
    (mul_pos e.valid.k_range.1 (lt_max_of_lt_right (sub_pos.mpr hp)))
    (tendsto_inv_nhdsGT_zero.comp shape)
  refine t.congr' ?_
  filter_upwards [speed_pos] with s hs
  rw [Function.comp_apply, inv_div, div_mul_div_cancel₀ hs.ne']
  rfl

/-- Sublinearity of the critical correction; as in Ao2.4, this alone
gives no estimate on the scale `typical`. -/
public theorem critical_small :
    (fun s => logSum (e.H e.q - e.penalty) (e.count s)) =o[soon] speed := by
  let p : Readout := fun i => if i = default then e.q else 0
  have hp : total p = e.q := by simp [p, total]
  have pressure := e.stats.pressure p
  unfold total at hp
  rw [hp, sub_self, max_self, mul_zero] at pressure
  have small : e.moment p =o[soon] speed :=
    isLittleO_of_tendsto' (speed_pos.mono (fun _ hs eq => (hs.ne' eq).elim)) pressure
  have bill := (e.critical_bill p (e.positive.trans_eq hp.symm)).trans_isLittleO noise_speed
  change total p = e.q at hp
  rw [hp] at bill
  have u := ((e.source_baseline.trans_isLittleO coarse_speed).add
    (e.arrival.baseline_law.size.trans_isLittleO typical_speed)).congr_left (fun _ => sub_add_cancel ..)
  exact ((small.sub bill).sub (u.const_mul_left e.q)).congr_left (fun _ => by rarith)

end Experiment

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
