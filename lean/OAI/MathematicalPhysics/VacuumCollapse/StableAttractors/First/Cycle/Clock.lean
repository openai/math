module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Normed.Group.AddCircle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleLast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# Clock and means (V C8.2, C8.4)

`hand` traverses the unit interval and back each period. A rate profile
on this interval averages to its integral. We get a primitive at the exact
mean, whose increments freeze (in the long-period limit, around arbitrary
centers) to those of the frozen rate times elapsed time.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

open Set Filter intervalIntegral

abbrev beat := Real.log 2
abbrev duration (n : ℕ) := n * beat

theorem beat_pos : 0 < beat := Real.log_pos (by norm_num)
theorem duration_pos {n : ℕ} (hn : 0 < n) : 0 < duration n :=
  mul_pos (by positivity) beat_pos

private def fold (x : ℝ) := 2 * ‖(x : UnitAddCircle)‖

private theorem fold_add (x : ℝ) : fold (x+1) = fold x := by simp [fold]

/-- Cyclic path label: normalized phase folded onto `[0,1]`, seam at zero. -/
def hand (n : ℕ) (t : ℝ) := fold (t / duration n)

theorem hand_zero (n : ℕ) : hand n 0 = 0 := by simp [hand, fold]

theorem hand_even (n : ℕ) (t : ℝ) : hand n (-t) = hand n t := by
  simp [hand, fold, neg_div]

theorem hand_periodic {n : ℕ} (hn : 0 < n) :
    Function.Periodic (hand n) (duration n) := by
  intro t
  rw [hand, add_div, div_self (duration_pos hn).ne', fold_add]
  rfl

theorem hand_mem (n : ℕ) (t : ℝ) : hand n t ∈ Icc (0:ℝ) 1 := by
  unfold hand fold
  refine ⟨by positivity, ?_⟩
  rw [UnitAddCircle.norm_eq]
  linarith only [abs_sub_round (t / duration n)]

private theorem fold_cont : Continuous fold :=
  (AddCircle.continuous_mk' 1).norm.const_mul 2

private theorem hand_cont (n : ℕ) : Continuous (hand n) :=
  fold_cont.comp (continuous_id.div_const _)

theorem hand_lip (n : ℕ) (t s : ℝ) :
    |hand n t - hand n s| ≤ 2 * |(t-s) / duration n| := by
  rw [hand, hand, fold, fold, ← mul_sub, abs_mul, abs_of_pos zero_lt_two]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [← AddCircle.coe_sub, ← sub_div]
  exact QuotientAddGroup.norm_mk_le_norm

section
variable {n : ℋ ℕ} {t s : ℋ ℝ} {y : ℝ}

theorem duration_up (hn : Large n) : Tendsto (fun [Cur] => duration n) curU atTop :=
  (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const beat_pos

theorem hand_sub (h : Cv ((t-s) / duration n) 0) : Cv (hand n t - hand n s) 0 :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
    (fun _ => hand_lip ..) (by simpa only [abs_zero, mul_zero] using h.abs.const_mul 2)

theorem hand_still (hs : Cv (hand n s) y) (h : Cv ((t-s) / duration n) 0) :
    Cv (hand n t) y := by simpa using (hand_sub h).add hs

variable (n t)

/-- Label frozen at time t. -/
def frozen := limUnder curU (fun [Cur] => hand n t)

theorem hand_cv : Cv (hand n t) (frozen n t) := by
  obtain ⟨_, _, h⟩ := exists_cv_mem isCompact_Icc (Ev.all (hand_mem n t))
  rwa [frozen, h.limUnder_eq]

theorem frozen_mem : frozen n t ∈ Icc (0:ℝ) 1 :=
  (hand_cv n t).mem_closed isClosed_Icc (Ev.all (hand_mem n t))

theorem frozen_zero : frozen n 0 = 0 :=
  Tendsto.limUnder_eq (by simp [hand_zero])

end

/-! ## Averaging over the unit interval -/

/-- A profile with specified mean. -/
structure HasMean (F : ℝ → ℝ) (m : ℝ) : Prop where
  cont : Continuous F
  eqn : ∫ x in 0..1, F x = m

variable {F G : ℝ → ℝ} {m k : ℝ}

namespace HasMean

theorem zero : HasMean (fun _ => 0) 0 := ⟨continuous_const, integral_zero ..⟩

theorem add (hf : HasMean F m) (hg : HasMean G k) : HasMean (fun x => F x + G x) (m+k) :=
  ⟨hf.cont.add hg.cont, by rw [integral_add (hf.cont.intervalIntegrable ..)
    (hg.cont.intervalIntegrable ..), hf.eqn, hg.eqn]⟩

theorem const_mul (hf : HasMean F m) (r : ℝ) : HasMean (fun x => r * F x) (r * m) :=
  ⟨hf.cont.const_mul r, by rw [integral_const_mul, hf.eqn]⟩

theorem mul_const (hf : HasMean F m) (r : ℝ) : HasMean (fun x => F x * r) (m*r) :=
  ⟨hf.cont.mul_const r, by rw [integral_mul_const, hf.eqn]⟩

theorem div_const (hf : HasMean F m) (r : ℝ) : HasMean (fun x => F x / r) (m/r) := by
  simpa only [div_eq_mul_inv] using hf.mul_const r⁻¹

private theorem fold_eq (hf : HasMean F m) : ∫ x in 0..1, F (fold x) = m := by
  have both := integral_comp_sub_left (a := 0) (b := 1/2) (fun x => F (fold x)) 1
  have sym (x : ℝ) : fold (1 - x) = fold x := by
    rw [sub_eq_add_neg, add_comm, fold_add]
    simp [fold]
  simp only [sym, sub_zero, sub_half] at both
  have eq : EqOn (fun x => F (fold x)) (fun x => F (2*x)) (uIcc 0 (1/2)) := by
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    have e : |x| = x := abs_of_nonneg hx.1
    change F (fold x) = _
    rw [fold, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [e, abs_one]; exact hx.2), e]
  have h : Continuous (fun x => F (fold x)) := hf.cont.comp fold_cont
  rw [← integral_add_adjacent_intervals (h.intervalIntegrable 0 (1/2)) (h.intervalIntegrable _ 1),
    ← both, integral_congr eq, integral_comp_mul_left _ two_ne_zero]
  norm_num [smul_eq_mul, hf.eqn]
  ring

end HasMean

/-- Primitive in time of a profile evaluated along the clock. -/
def ramp (F : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  ∫ x in 0..t, F (hand n x)

namespace HasMean

variable (hf : HasMean F m)
include hf

theorem continuous_ramp (n : ℕ) : Continuous (ramp F n) :=
  continuous_primitive (hf.cont.comp (hand_cont n)).intervalIntegrable 0

theorem shift {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ramp F n (t+duration n) - ramp F n t = m * duration n := by
  have hp : Function.Periodic (fun x => F (hand n x)) (duration n) :=
    fun x => congrArg F (hand_periodic hn x)
  unfold ramp
  rw [hp.intervalIntegral_add_eq_add 0 t (hf.cont.comp (hand_cont n)).intervalIntegrable,
    add_sub_cancel_left, zero_add]
  have e := integral_comp_div (a := 0) (b := duration n) (fun x => F (fold x)) (duration_pos hn).ne'
  rw [zero_div, div_self (duration_pos hn).ne', hf.fold_eq, smul_eq_mul, mul_comm] at e
  exact e

private theorem mv (n : ℕ) (a b : ℝ) : ∃ c ∈ uIcc a b,
    ramp F n b - ramp F n a = F (hand n c) * (b-a) := by
  have h : Continuous (fun x => F (hand n x)) := hf.cont.comp (hand_cont n)
  unfold ramp
  rw [integral_interval_sub_left (h.intervalIntegrable ..) (h.intervalIntegrable ..)]
  simpa using exists_eq_const_mul_intervalIntegral_of_nonneg
    (μ := MeasureTheory.volume) (a := a) (b := b) (g := fun _ => 1)
    h.continuousOn intervalIntegrable_const (fun _ _ => zero_le_one)

variable {n : ℋ ℕ} (hn : Large n)
include hn

/-- The primitive freezes to linear drift with the frozen rate. -/
theorem freeze {s t : ℋ ℝ} {y d : ℝ} (hs : Cv (hand n s) y) (ht : Cv (t-s) d) :
    Cv (ramp F n t - ramp F n s) (F y * d) := by
  obtain ⟨c, hc⟩ := Ev.exists_iff.mp (Ev.all (hf.mv n s t))
  have hc' : Cv ((c-s) / duration n) 0 := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (ht.abs.div_atTop (duration_up hn))
    evt [hc, hn.eventually (eventually_gt_atTop 0)] with h pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (duration_pos pos)]
    exact div_le_div_of_nonneg_right (abs_sub_left_of_mem_uIcc h.1) (duration_pos pos).le
  exact (((hand_still hs hc').post hf.cont.continuousAt).mul ht).congr'
    (hc.mono fun h => h.2.symm)

omit hf hn in
private theorem accumulate (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (ε : ℝ)
    (add : ∀ t u v, f t u + f u v = f t v)
    (step : ∀ t, |f t (t+beat) - (g (t+beat) - g t)| ≤ ε * beat)
    (k : ℕ) : |f 0 (duration k) - (g (duration k) - g 0)| ≤ ε * duration k := by
  induction k with
  | zero =>
    have : f 0 0 = 0 := by linarith only [add 0 0 0]
    simp [duration, this]
  | succ k ih =>
    have hs : duration (k+1) = duration k + beat := by simp [duration, add_mul]
    rw [hs, ← add 0 (duration k), mul_add]
    have alg (a b c d e : ℝ) : a+b - (e-c) = (a - (d-c)) + (b - (e-d)) := by ring
    rw [alg _ _ _ (g (duration k))]
    exact (abs_add_le ..).trans (add_le_add ih (step _))

/-- Riemann-sum argument: sum the differences from the primitive over
log-2 blocks; on each block they are small by the freezing property. -/
theorem average (inc : ℋ (ℝ → ℝ → ℝ))
    (add : Ev (∀ t u v, inc t u + inc u v = inc t v))
    (step : ∀ t : ℋ ℝ, Cv (inc t (t+beat)) (F (frozen n t) * beat)) :
    Cv (inc 0 (duration n) / duration n) m := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have est : Ev (∀ t, |inc t (t+beat) - (ramp F n (t+beat) - ramp F n t)| ≤ ε/2 * beat) := by
    refine Ev.forall_iff.mpr fun t => ?_
    exact ((step t).sub (hf.freeze (d := beat) hn (hand_cv n t) (by simp))).abs.eventually
      (ge_mem_nhds (by rw [sub_self, abs_zero]; exact mul_pos (half_pos he) beat_pos))
  evt [add, est, hn.eventually (eventually_gt_atTop 0)] with a e pos
  have h := accumulate _ _ _ a e n
  have hs := hf.shift pos 0
  rw [zero_add] at hs
  rw [hs] at h
  have p := duration_pos pos
  rw [Real.dist_eq, div_sub' p.ne', mul_comm _ m, abs_div, abs_of_pos p]
  exact ((div_le_iff₀ p).mpr h).trans_lt (half_lt_self he)

end HasMean

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
