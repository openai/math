module

public import OAI.NumberTheory.Beal.PrimeEstimate.Desmooth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Prime number theorem estimates for Beal (partial summation and completion)

`OAI.NumberTheory.Beal.PrimeEstimate.result` supplies the estimates of `OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm`. We prove PNT for
rational primes, with classical de la Vallée Poussin error, by a variant of
the classical method.

Roadmap (`OAI/NumberTheory/Beal/PrimeEstimate`):
* `Laplace`, `Right`: zeta function machinery/bounds, especially the transform
  of `error x` (ψ error at exp x).
* `Disk`, `Strip`: local log derivative bounds by induction, and the zero-free
  strip.
* `Inversion`, `Contour`: bound `smooth` (primitive of error) via Fourier
  inversion and contour shift applied directly to the error. The transform is
  regular in particular at 1 as the error subtracts the expected main term.
  Choose the strip with log-height on the scale of √x, controlling both the
  tail and the shifted contour contributions.
* `Desmooth`: deduce bounds for ψ, then for θ (sum of log p).
* This file: deduce estimates on sums of (log p)/p over intervals (simplifying
  later approximations), and existence of primes in short intervals.
-/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology

namespace OAI.NumberTheory.Beal.PrimeEstimate

abbrev P := Nat.Primes
def lp (p : P) := log p.val
def wt (p : P) := lp p / p.val

lemma pp (p : P) : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
lemma lp_pos (p : P) : 0 < lp p := log_pos (by exact_mod_cast p.property.one_lt)
lemma wt_nonneg (p : P) : 0 ≤ wt p := div_nonneg (lp_pos p).le (pp p).le

def e (t : ℝ) := th t * exp (-t) - 1

lemma e_ii (a b : ℝ) : IntervalIntegrable e volume a b :=
  ((th_mono.intervalIntegrable.mul_continuousOn
    (continuous_id'.neg.rexp.continuousOn)).sub intervalIntegrable_const)

def step (p : P) : ℝ → ℝ :=
  (Ici (lp p)).indicator (fun t => lp p * exp (-t))

lemma step_integral {p : P} {x : ℝ} (hp : p ∈ primes x) :
    ∫ t in Ioc 0 x, step p t = wt p - lp p * exp (-x) := by
  have hx : lp p ≤ x := mem_primes.mp hp
  have h : Ioc 0 x ∩ Ici (lp p) = Icc (lp p) x := by
    ext t
    simp only [mem_inter_iff,mem_Ioc,mem_Ici,mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨(lp_pos p).trans_le h.1,h.2⟩,h.1⟩⟩
  rw [step,setIntegral_indicator measurableSet_Ici,h, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -exp (-t)) (f' := fun t => exp (-t)) _
      (continuous_id'.neg.rexp.intervalIntegrable _ _)]
  · rw [exp_neg (lp p), lp, exp_log (pp p)]
    unfold wt lp
    ring
  · intro t _
    simpa using! (hasDerivAt_id' t).neg.exp.neg

lemma step_sum {x t : ℝ} (ht : t ≤ x) :
    th t * exp (-t) = ∑ p ∈ primes x, step p t := by
  have h : primes t = (primes x).filter (fun p => lp p ≤ t) := by
    ext p
    rw [Finset.mem_filter,mem_primes,mem_primes]
    exact ⟨fun h => ⟨h.trans ht,h⟩, And.right⟩
  rw [th,h,Finset.sum_mul,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [step]
  split
  · rw [indicator_of_mem (by assumption)]
    rfl
  · rw [indicator_of_notMem (by assumption)]

lemma cum {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ primes x, wt p = x + 1 + e x + ∫ t in 0..x, e t := by
  have he : (∫ t in 0..x, e t) + x = (∑ p ∈ primes x, wt p) - th x * exp (-x) := by
    calc
      _ = ∫ t in 0..x, e t + 1 := by
        rw [intervalIntegral.integral_add (e_ii ..) intervalIntegrable_const]
        simp
      _ = ∫ t in Ioc 0 x, ∑ p ∈ primes x, step p t := by
        rw [intervalIntegral.integral_of_le hx]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [e,sub_add_cancel,step_sum ht.2]
      _ = _ := by
        rw [integral_finsetSum, th, Finset.sum_mul, ← Finset.sum_sub_distrib]
        · exact Finset.sum_congr rfl fun _ hp => step_integral hp
        · exact fun p _ =>
            ((continuous_const.mul continuous_id'.neg.rexp).intervalIntegrable 0 x).1.integrable.indicator
              measurableSet_Ici
  rw [show th x * exp (-x) = e x + 1 by rw [e]; ring] at he
  linarith

def δ (d t : ℝ) := exp (-d * √t)
def major (d t : ℝ) := δ d t * (d / (4 * √t))

lemma delta_cont (d : ℝ) : Continuous (δ d) := by unfold δ; fun_prop

lemma majorant :
    ∃ d, 0 < d ∧ ∀ᶠ t in atTop,
      0 < t ∧ |e t| ≤ major d t ∧ |e t| ≤ δ d t / 2 := by
  obtain ⟨c,hc,h⟩ := pnt
  let d := c/2
  have hd : 0 < d := by positivity
  refine ⟨d, hd, ?_⟩
  filter_upwards [h, tendsto_sqrt_atTop.eventually (eventually_ge_atTop d),
    eventually_gt_atTop 0, tendsto_sqrt_atTop.eventually
      ((tendsto_exp_mul_div_rpow_atTop 1 d hd).eventually (eventually_ge_atTop (4/d)))]
    with t he ht ht₀ hb
  rw [rpow_one] at hb
  have he' : |e t| ≤ major d t := by
    calc
      _ = |th t - exp t| * exp (-t) := by
        rw [← abs_of_pos (exp_pos (-t)), ← abs_mul]
        rw [sub_mul, ← exp_add, add_neg_cancel, exp_zero,e]
      _ ≤ exp (t - c * √t) * exp (-t) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = δ d t * (1 / exp (d * √t)) := by
        rw [δ,mul_one_div,← exp_sub,← exp_add]
        dsimp [d]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        rw [div_le_div_iff₀ hd (by positivity)] at hb
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
  refine ⟨ht₀, he', he'.trans ?_⟩
  rw [major,div_eq_mul_one_div (δ d t)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma major_ii {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (d : ℝ) :
    IntervalIntegrable (major d) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hy]
  refine (delta_cont d).continuousOn.mul (continuousOn_const.div
    (continuousOn_const.mul continuousOn_id.sqrt) (fun t ht => ?_))
  have := hx.trans_le ht.1
  positivity

lemma major_deriv (d : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => -(δ d t / 2)) (major d t) t := by
  convert! ((((hasDerivAt_sqrt ht.ne').const_mul (-d)).exp).div_const 2).neg using 1
  unfold major δ
  ring

def interval (x y : ℝ) := primes y \ primes x

lemma interval_mem {x y : ℝ} {p : P} :
    p ∈ interval x y ↔ lp p ≤ y ∧ x < lp p := by
  rw [interval,Finset.mem_sdiff,mem_primes,mem_primes,not_le]
  rfl

lemma mertens_interval :
    ∃ d, 0 < d ∧ ∃ a, ∀ x y : ℝ, a ≤ x → x ≤ y →
      |(∑ p ∈ interval x y, wt p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,h⟩ := majorant
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  refine ⟨d,hd,a, fun x y hx hy => ?_⟩
  obtain ⟨hx₀,_,hx'⟩ := ha x hx
  have hy' := (ha y (hx.trans hy)).2.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le hy (f := e)
    (Eventually.of_forall fun t ht => (ha t (hx.trans ht.1.le)).2.1)
    (major_ii hx₀ hy d)
  rw [Real.norm_eq_abs, intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (major_ii hx₀ hy d) (f := fun t => -(δ d t / 2))] at hi
  · have hs : primes x ⊆ primes y :=
      fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans hy)
    rw [interval,Finset.sum_sdiff_eq_sub hs,cum hx₀.le,cum (hx₀.le.trans hy),abs_le]
    have := intervalIntegral.integral_add_adjacent_intervals (e_ii 0 x) (e_ii x y)
    rw [abs_le] at hx' hy' hi
    constructor <;> linarith
  · rw [uIcc_of_le hy]
    exact fun t ht => major_deriv d (hx₀.trans_le ht.1)

lemma wt_mono {s t : Finset P} (h : s ⊆ t) :
    ∑ p ∈ s, wt p ≤ ∑ p ∈ t, wt p :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun p _ _ => wt_nonneg p)

lemma mertens :
    ∃ d, 0 < d ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → ∀ s : Finset P,
      (∀ p, x < lp p → lp p < y → p ∈ s) →
      (∀ p ∈ s, x ≤ lp p ∧ lp p ≤ y) →
      |(∑ p ∈ s, wt p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,a,h⟩ := mertens_interval
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop a] with x hx y hy s h₁ h₂
  let W := ∑ p ∈ s, wt p
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases hy.eq_or_lt with rfl|hy
    · rw [sub_self, sub_zero]
      exact (neg_nonpos.mpr (exp_pos _).le).trans (Finset.sum_nonneg fun p _ => wt_nonneg p)
    have hc : Continuous (fun t => W - (t-x)) := by fun_prop
    apply ge_of_tendsto (hc.continuousWithinAt (s := Iio y) (x := y))
    filter_upwards [Ioo_mem_nhdsLT hy] with t ht
    exact (abs_le.mp (h x t hx.le ht.1.le)).1.trans (sub_le_sub (wt_mono (by
      intro p hp
      exact h₁ p (interval_mem.mp hp).2 ((interval_mem.mp hp).1.trans_lt ht.2))) le_rfl)
  · have hc : Continuous (fun t => W - (y-t)) := by fun_prop
    apply le_of_tendsto_of_tendsto (hc.continuousWithinAt (s := Iio x) (x := x))
      (delta_cont d).continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT hx] with t ht
    have hs : s ⊆ interval t y :=
      fun p hp => interval_mem.mpr ⟨(h₂ p hp).2,ht.2.trans_le (h₂ p hp).1⟩
    exact (sub_le_sub (wt_mono hs) le_rfl).trans
      (abs_le.mp (h t y ht.1.le (ht.2.le.trans hy))).2

/-- Prime number theorem estimates used for Beal. -/
public theorem result : Result where
  theta := pnt
  mertens := mertens
  exists_prime := by
    obtain ⟨d,hd,h⟩ := mertens
    refine ⟨d/2, by positivity, ?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with x h hx
    let y := x + δ (d/2) x
    have hy : x ≤ y := le_add_of_nonneg_right (exp_pos _).le
    change ∃ p, x < lp p ∧ lp p < y
    by_contra! hn
    have he := (abs_le.mp (h y hy ∅
      (fun p hp hq => (hq.not_ge (hn p hp)).elim)
      (by simp))).1
    rw [Finset.sum_empty, show y-x = _ from add_sub_cancel_left x _, zero_sub] at he
    exact (show δ d x < δ (d/2) x from exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (by linarith) (by positivity))).not_ge
        (neg_le_neg_iff.mp he)

end OAI.NumberTheory.Beal.PrimeEstimate
