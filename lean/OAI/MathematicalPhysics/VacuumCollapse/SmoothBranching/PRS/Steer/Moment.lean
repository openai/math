module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Radial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Oscillatory label bumps and near-horizon cancellation

Elementary one-dimensional tools for steering the two horizons
simultaneously by the same launch. Smooth bumps cancel many full
moments while leaving a nonzero half-moment (`exists_cancel`).

Part of low-mode stationary steering for SB independent
(cf. PRS I.E; our low-energy probes take the place of high
angular controls); also used for IV steering, with its scalar channel.

For an EF stress kernel in a small neighborhood of a simple
horizon we compute the through and left-hand moments seen by
an adjoint response kernel. The leading term is detected only
when cutting the interval at the horizon itself. This uses
only a **fixed** number of derivatives, even though the
decay order of this leading term grows with 1/κ.
See `Pulse`, `Pulse.weighted_through`, `Focus`.

`Pulse.remainder`: bridge estimate for the part not in the
near model. `Trial.drill`: passage to response predictions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff FastInstances

open Real MeasureTheory

section

/-- Unit-scale bump cancelling moments through `k`. -/
structure Cancel (k : ℕ) (d : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ d
  support (x) : d x ≠ 0 → |x| ≤ 1
  cancel (n : ℕ) : n ≤ k → (∫ x in (-1 : ℝ)..1, x ^ n * d x) = 0

def part (p : ℝ) (d : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ p * d x

variable {d : ℝ → ℝ} {k : ℕ}

theorem Cancel.of_le (hd : Cancel k d) {j} (hj : j ≤ k) : Cancel j d where
  cd := hd.cd
  support := hd.support
  cancel _ hn := hd.cancel _ (hn.trans hj)

private lemma reflect_moment (n : ℕ) (d : ℝ → ℝ) :
    (∫ x in (-1 : ℝ)..1, x ^ n * d (-x)) = (-1) ^ n * ∫ x in (-1 : ℝ)..1, x ^ n * d x := by
  have he := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
    (fun x => x ^ n * d (-x))
  rw [neg_neg] at he
  rw [← he, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [neg_neg, neg_pow, mul_assoc]

theorem Cancel.neg (hd : Cancel k d) : Cancel k (fun x => d (-x)) where
  cd := hd.cd.comp contDiff_id.neg
  support x h := abs_neg x ▸ hd.support (-x) h
  cancel n hn := by rw [reflect_moment, hd.cancel n hn, mul_zero]

/-- Changing orientation at one of the horizons. -/
theorem Cancel.reorient (hd : Cancel k d) {s : ℝ} (hs : |s| = 1) :
    Cancel k (fun x => d (s * x)) := by
  rcases (abs_eq zero_le_one).mp hs with h | h
  · simpa only [h, one_mul] using hd
  · simpa only [h, neg_one_mul] using hd.neg

/-! ## A bump with prescribed half-moment -/

section

variable {p : ℝ}

/-- The `j`-th dilation difference. -/
private def step (j : ℕ) (d : ℝ → ℝ) (x : ℝ) :=
  d x - (2 ^ j * 2) * d (2 * x)

private lemma part_step {q : ℝ} (hq : 0 ≤ q) (hd : Continuous d)
    (hs : ∀ x, d x ≠ 0 → x < 1) (j : ℕ) :
    part q (step j d) = (1 - 2 ^ j / (2 : ℝ) ^ q) * part q d := by
  let f := fun x : ℝ => x ^ q * d x
  have hc : Continuous f := (continuous_rpow_const hq).mul hd
  have he : (∫ x in (0 : ℝ)..2, f x) = part q d := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 2)]
    have hz : (∫ x in (1 : ℝ)..2, f x) = 0 := by
      rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := 2) (μ := volume)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      simp [f, not_ne_iff.mp (fun h => (hs x h).not_ge hx.1)]
    rw [hz, add_zero]; rfl
  let c := (2 ^ j / (2 : ℝ) ^ q) * 2
  have hc' : Continuous (fun x => c * f (2 * x)) :=
    continuous_const.mul (hc.comp (continuous_const.mul continuous_id))
  calc
    _ = ∫ x in (0 : ℝ)..1, f x - c * f (2 * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      unfold step f c
      rw [Real.mul_rpow (by norm_num) hx.1]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) (hc'.intervalIntegrable ..),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f
          (by norm_num : (2 : ℝ) ≠ 0), mul_zero, mul_one, he, smul_eq_mul]
      change part q d - _ = _
      unfold c; rarith

private lemma partial_cancel (hp : 0 ≤ p) (k : ℕ) :
    ∃ d, ContDiff ℝ ∞ d ∧ (∀ x, d x ≠ 0 → x ∈ Ioo 0 1) ∧ part p d ≠ 0 ∧
      ∀ n : ℕ, n < k → (n : ℝ) ≠ p → part (n : ℝ) d = 0 := by
  induction k with
  | zero =>
    let b : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    refine ⟨b, b.contDiff, fun x hx => ?_, ne_of_gt ?_, fun n hn => (Nat.not_lt_zero n hn).elim⟩
    · change x ∈ Function.support ⇑b at hx
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      dsimp [b] at hx
      constructor <;> rarith [hx.1, hx.2]
    · apply intervalIntegral.integral_pos zero_lt_one
        ((continuous_rpow_const hp).mul b.continuous).continuousOn
      · exact fun x hx => mul_nonneg (Real.rpow_nonneg hx.1.le _) b.nonneg
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [Pi.mul_apply, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
        positivity
  | succ k ih =>
    obtain ⟨d, cd, hs, hp', he⟩ := ih
    by_cases h : (k : ℝ) = p
    · refine ⟨d, cd, hs, hp', fun n hn hne => he n ?_ hne⟩
      exact lt_of_le_of_ne (Nat.le_of_lt_succ hn) (fun e => hne (e.symm ▸ h))
    have recu (q : ℝ) (hq : 0 ≤ q) :=
      part_step hq cd.continuous (fun x hx => (hs x hx).2) k
    refine ⟨step k d, cd.sub (contDiff_const.mul
      (cd.comp (contDiff_const.mul contDiff_id))), fun x hx => ?_, ?_, fun n hn hne => ?_⟩
    · by_cases hx0 : d x = 0
      · have hx2 := hs (2 * x) (fun e => hx (by simp [step, hx0, e]))
        constructor <;> rarith [hx2.1, hx2.2]
      · exact hs x hx0
    · rw [recu p hp]
      refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm fun e => h ?_)) hp'
      apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective
      dsimp
      rw [Real.rpow_natCast]
      exact (div_eq_one_iff_eq (by positivity)).mp e
    · rw [recu n (by positivity)]
      rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | hl
      · rw [Real.rpow_natCast, div_self (by positivity), sub_self, zero_mul]
      · rw [he n hl hne, mul_zero]

/-- Always possible to preserve a half-moment; for noninteger order
we can do so even with `d` vanishing on the negative half-line and at zero. -/
theorem exists_cancel (hp : 0 ≤ p) (k : ℕ) :
    ∃ d, Cancel k d ∧ part p d ≠ 0 ∧
      ((∀ n : ℕ, (n : ℝ) ≠ p) → ∀ x, d x ≠ 0 → 0 < x) := by
  obtain ⟨d, cd, hs, hp', he⟩ := partial_cancel hp (k + 1)
  have hz (x : ℝ) (hx : x ≤ 0) : d x = 0 :=
    not_ne_iff.mp fun h => (hs x h).1.not_ge hx
  have hfull (n : ℕ) (hn : n ≤ k) (hne : (n : ℝ) ≠ p) :
      (∫ x in (-1 : ℝ)..1, x ^ n * d x) = 0 := by
    have hc : Continuous (fun x => x ^ n * d x) := (continuous_id'.pow n).mul cd.continuous
    have hpart : (∫ x in (0 : ℝ)..1, x ^ n * d x) = 0 := by
      simpa only [part, Real.rpow_natCast] using he n (Nat.lt_succ_iff.mpr hn) hne
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
    change _ + (∫ x in (0 : ℝ)..1, x ^ n * d x) = 0
    rw [hpart, add_zero]
    apply Eq.trans _ (intervalIntegral.integral_zero (a := (-1 : ℝ)) (b := 0) (μ := volume))
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [hz x hx.2, mul_zero]
  have hs' (x : ℝ) (hx : d x ≠ 0) : |x| ≤ 1 := by
    rw [abs_of_pos (hs x hx).1]
    exact (hs x hx).2.le
  by_cases hi : ∀ n : ℕ, (n : ℝ) ≠ p
  · exact ⟨d, ⟨cd, hs', fun n hn => hfull n hn (hi n)⟩, hp', fun _ x hx => (hs x hx).1⟩
  obtain ⟨m, hm⟩ := not_forall.mp hi
  refine ⟨fun x => d x - (-1) ^ m * d (-x), ⟨cd.sub (contDiff_const.mul
    (cd.comp contDiff_id.neg)), ?_, ?_⟩, ?_, fun h => (hi h).elim⟩
  · intro x h
    by_cases hx : d x = 0
    · rw [← abs_neg]
      exact hs' _ (fun e => h (by rw [e, hx, mul_zero, sub_self]))
    · exact hs' x hx
  · intro n hn
    simp_rw [mul_sub, mul_left_comm _ ((-1 : ℝ) ^ m)]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, reflect_moment]
    · by_cases e : n = m
      · rw [e, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, sub_self]
      · have : (n : ℝ) ≠ p := by rw [← not_ne_iff.mp hm]; exact_mod_cast e
        rw [hfull n hn this, mul_zero, mul_zero, sub_self]
    · exact ((continuous_id.pow n).mul cd.continuous).intervalIntegrable ..
    · exact (continuous_const.mul ((continuous_id.pow n).mul
        (cd.continuous.comp continuous_id.neg))).intervalIntegrable ..
  · apply ne_of_eq_of_ne _ hp'
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    dsimp
    rw [hz _ (neg_nonpos_of_nonneg hx.1), mul_zero, sub_zero]

end

/-! ## Taylor test -/

namespace Cancel

variable {t : ℝ}

private theorem scaled (hd : Cancel k d) (ht : 0 < t) {n} (hn : n ≤ k) :
    (∫ x in -t..t, x ^ n * d (x / t)) = 0 := by
  have e := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1)
    (fun x => x ^ n * d (x / t)) ht.ne'
  simp only [mul_div_cancel_left₀ _ ht.ne', mul_pow, mul_assoc, intervalIntegral.integral_const_mul,
    hd.cancel n hn, mul_zero, mul_one, mul_neg_one, smul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero ht.ne')

private theorem shifted (hd : Cancel k d) (ht : 0 < t) {n} (hn : n ≤ k) :
    (∫ x in -t..t, (x + t) ^ n * d (x / t)) = 0 := by
  simp_rw [add_pow, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hn
    calc
      _ = ∫ x in -t..t, (t ^ (n - j) * (n.choose j : ℝ)) * (x ^ j * d (x / t)) :=
          intervalIntegral.integral_congr fun _ _ => by ac_rfl
      _ = 0 := by rw [intervalIntegral.integral_const_mul, hd.scaled ht hj', mul_zero]
  · intro j _
    exact ((((continuous_id.pow j).mul continuous_const).mul continuous_const).mul
      (hd.cd.continuous.comp (continuous_id.div_const t))).intervalIntegrable ..

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem taylor_zero (hd : Cancel k d) (ht : 0 < t) (f : ℝ → E) :
    (∫ x in -t..t, d (x / t) • taylorWithinEval f k (Icc (-t) t) (-t) x) = 0 := by
  simp_rw [taylor_within_apply, Finset.smul_sum, smul_smul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [intervalIntegral.integral_smul_const]
    refine smul_eq_zero.mpr (.inl ?_)
    calc
      _ = ∫ x in -t..t, (j.factorial : ℝ)⁻¹ * ((x + t) ^ j * d (x / t)) :=
          intervalIntegral.integral_congr fun _ _ => by rw [sub_neg_eq_add]; ac_rfl
      _ = 0 := by rw [intervalIntegral.integral_const_mul, hd.shifted ht hj', mul_zero]
  · intro j _
    exact (((hd.cd.continuous.comp (continuous_id.div_const t)).mul
      (continuous_const.mul ((continuous_id.sub continuous_const).pow j))).smul
        continuous_const).intervalIntegrable ..

theorem bounded (hd : Cancel k d) : ∃ C, 0 ≤ C ∧ ∀ x, |d x| ≤ C := by
  obtain ⟨C, h⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1)
    |>.exists_bound_of_continuousOn hd.cd.continuous.continuousOn
  refine ⟨max C 0, le_max_right .., fun x => ?_⟩
  by_cases hx : d x = 0
  · rw [hx, abs_zero]; exact le_max_right ..
  · exact (h x (abs_le.mp (hd.support x hx))).trans (le_max_left ..)

/-- Taylor test on a small interval; uniform for any family of payloads
with the given jet bound. -/
theorem estimate (hd : Cancel k d) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ (f : ℝ → E),
      (∀ x ∈ Icc (-t) t, ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f x ∧ jnorm (k + 1) f x ≤ M) →
      ‖∫ x in -t..t, d (x / t) • f x‖ ≤ C * t ^ (k + 2) := by
  obtain ⟨D, hD, bD⟩ := hd.bounded
  refine ⟨D * M * 2 ^ (k + 2), by positivity, ?_⟩
  intro t ht f hf
  let p := taylorWithinEval f k (Icc (-t) t) (-t)
  have htt : -t < t := neg_lt_self ht
  have cd : ContDiffOn ℝ (k + 1) f (Icc (-t) t) := fun x hx => by
    simpa only [Nat.cast_add, Nat.cast_one] using (hf x hx).1.contDiffWithinAt
  have it (x) (hx : x ∈ Icc (-t) t) :
      ‖iteratedDerivWithin (k + 1) f (Icc (-t) t) x‖ ≤ M := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc htt) (hf x hx).1 hx,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact jnorm_le_iff.mp (hf x hx).2 _ le_rfl
  have cp : Continuous p := by
    change Continuous (fun x => taylorWithinEval _ _ _ _ x)
    simp_rw [taylor_within_apply]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.mul ((continuous_id.sub continuous_const).pow i)).smul continuous_const
  have e : (∫ x in -t..t, d (x / t) • f x) = ∫ x in -t..t, d (x / t) • f x - d (x / t) • p x := by
    have C : Continuous (fun x => d (x / t)) :=
      hd.cd.continuous.comp (continuous_id.div_const _)
    rw [intervalIntegral.integral_sub]
    · rw [hd.taylor_zero ht, sub_zero]
    · exact (C.continuousOn.smul cd.continuousOn).intervalIntegrable_of_Icc htt.le
    · exact (C.smul cp).intervalIntegrable ..
  rw [e]
  suffices ∀ x ∈ uIoc (-t) t, ‖d (x / t) • f x - d (x / t) • p x‖ ≤ D * (M * (2 * t) ^ (k + 1)) by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const this).trans
    rw [abs_of_nonneg (sub_nonneg.mpr htt.le)]
    exact le_of_eq (by ring)
  rw [uIoc_of_le htt.le]
  intro x hx
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul (bD _) _ (norm_nonneg _) hD
  apply (taylor_mean_remainder_bound htt.le cd (Ioc_subset_Icc_self hx) it).trans
  have : 0 ≤ x - -t := sub_nonneg.mpr hx.1.le
  apply (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this (by rarith [hx.2]) _) hM

end Cancel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rectangle_swap {f : ℝ → ℝ → E} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : Continuous (Function.uncurry f))
    (P : ℝ → ℝ → Prop) [DecidableRel P] (hp : MeasurableSet {v : ℝ × ℝ | P v.1 v.2}) :
    (∫ x in a..b, ∫ y in c..d, if P x y then f x y else 0) =
      ∫ y in c..d, ∫ x in a..b, if P x y then f x y else 0 := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  have i := IntegrableOn.mono_set
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (prod_mono (Ioc_subset_Icc_self (a := a) (b := b))
      (Ioc_subset_Icc_self (a := c) (b := d))) (μ := volume.prod volume)
  refine (i.integrable.indicator hp).congr (Eventually.of_forall fun v => ?_)
  by_cases hv : P v.1 v.2 <;> simp [hv, Function.uncurry]

end

/-! ## Near-horizon moment model

`x` is the EF potential q. `p` is the decay exponent (twice the reciprocal
horizon rate). `d` is our signed launch shape, `t→0+` the limit parameter.
The brightness used for linear steering is supported in a label window of
size `w = t*r`. Use an intermediate scale `r = t^N`, with a cutoff to z≤r
defining the **near** term. Error costs are O(r^N).

In (z,e) variables where e is energy,
`x = z²/2 - e z`. In computing a weighted moment of stress across the
horizon, we **integrate e first**. The regularized ray kernel is smooth in
(e,z) near zero through a fixed number of derivatives. Cancellation of
moments in e then pays for the full near term. Cutting at the horizon,
however, uncovers a triangular integral (see below).

Precisely, our model for the near stress is

    near(x) = ∫_{0<z≤r} z^{p-3} mask(z) d(e/w) K(e,z) dz,
    e = z/2 - x/z.

Here `K` is C^6 near zero, values typically a tensor source
in a finite-dimensional space of angular polynomials. Eventually
this formula will be exact up to the error cost, with *zero*
error for x≤0. The claims we need:

* `through`: the full x integral (any fixed interval through zero)
  is O(err). Indeed, `swap` changes this to dz on [0,r] outer,
  z de on [-w,w] inner. Against `d(e/w)` the smooth kernel K gains
  w⁷ after e integration, by `Cancel.estimate`; thus the
  whole integral is O(r^{p+6}).
* `left_triangle`: integrate only the x≤0 side. Here the
  triangular integral gives a half-moment when tested against
  a kernel with homogeneous leading part.

These will also be used with x-dependent linear weights from
an adjoint kernel.
-/

structure Pulse where
  p : ℝ
  d : ℝ → ℝ
  k : ℕ
  N : ℝ
  hp : 10 ≤ p
  hd : Cancel k d
  hk : N ^ 2 ≤ k
  low : p + 4 ≤ N
  high : N ≤ p + 6

def back (e z : ℝ) := z ^ 2 / 2 - e * z

open Sphere.Radial

theorem back_energy (x) {z} (hz : z ≠ 0) : back (energy x z) z = x := by
  rw [back, energy, div_mul_cancel₀ _ hz, sub_sub_cancel]

theorem energy_back (e) {z} (hz : z ≠ 0) : energy (back e z) z = e := by
  rw [energy, back, sub_sub_cancel, mul_div_cancel_right₀ _ hz]

namespace Pulse

variable (s : Pulse) {t : ℝ}

def r (t : ℝ) := t ^ s.N

def w (t : ℝ) := t * s.r t

def err (t : ℝ) := (s.r t) ^ s.N

/-- Horizon reading scale. -/
def scale (j : ℕ) (t : ℝ) := (s.w t) ^ (s.p + j + 1)

lemma hN : 0 < s.N := by rarith [s.hp, s.low]

lemma hp0 : 0 ≤ s.p := by rarith [s.hp]

lemma p3 : 0 < s.p - 3 := by rarith [s.hp]

lemma hd5 : Cancel 5 s.d := by
  refine s.hd.of_le ?_
  have h : (5 : ℝ) ≤ s.k := by
    have : (10 : ℝ) ^ 2 ≤ s.N ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by rarith [s.hp, s.low]) _
    rarith [this, s.hk]
  exact_mod_cast h

lemma r_pos (ht : 0 < t) : 0 < s.r t := Real.rpow_pos_of_pos ht _

lemma w_pos (ht : 0 < t) : 0 < s.w t := mul_pos ht (s.r_pos ht)

lemma err_pos (ht : 0 < t) : 0 < s.err t := Real.rpow_pos_of_pos (s.r_pos ht) _

lemma scale_pos (j : ℕ) (ht : 0 < t) : 0 < s.scale j t :=
  Real.rpow_pos_of_pos (s.w_pos ht) _

lemma r_le (ht : t ∈ Ioc (0 : ℝ) 1) : s.r t ≤ 1 :=
  Real.rpow_le_one ht.1.le ht.2 s.hN.le

lemma w_le (ht : t ∈ Ioc (0 : ℝ) 1) : s.w t ≤ s.r t :=
  mul_le_of_le_one_left (s.r_pos ht.1).le ht.2

lemma cost_near (ht : t ∈ Ioc (0 : ℝ) 1) :
    (s.r t) ^ (s.p + 6) ≤ s.err t :=
  Real.rpow_le_rpow_of_exponent_ge (s.r_pos ht.1) (s.r_le ht) s.high

lemma cost_far (ht : t ∈ Ioc (0 : ℝ) 1) :
    t ^ (s.k + 2) ≤ s.err t := by
  rw [← Real.rpow_natCast]
  rw [err, r, ← Real.rpow_mul ht.1.le]
  apply Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2
  push_cast
  rarith [s.hk]

private lemma pow_decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_rpow_const ha.le).continuousAt (x := 0)
  rw [ContinuousAt, Real.zero_rpow ha.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem decay_ratio {j : ℕ} (hj : j ≤ 2) :
    Tendsto (fun t => s.err t / s.scale j t) (𝓝[>] 0) (𝓝 0) := by
  have gap : s.p + j + 2 ≤ s.N := by
    have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    rarith [hj', s.low]
  have h : 0 < s.N * s.N - (1 + s.N) * (s.p + j + 1) := by
    rarith [gap, mul_le_mul_of_nonneg_left gap s.hN.le]
  refine (pow_decay h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.rpow_sub ht, Real.rpow_mul ht.le, Real.rpow_mul ht.le, Real.rpow_add ht, Real.rpow_one]
  rfl

lemma r_tendsto : Tendsto s.r (𝓝[>] 0) (𝓝 0) := pow_decay s.hN

lemma w_tendsto : Tendsto s.w (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  unfold w
  simpa only [mul_zero] using h.mul s.r_tendsto

lemma tiny_rect {P : ℝ × ℝ → Prop} (h : ∀ᶠ u in 𝓝 (0, 0), P u) :
    ∀ᶠ t in 𝓝[>] 0, ∀ e z, |e| ≤ s.r t → |z| ≤ s.r t → P (e, z) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [s.r_tendsto.eventually (gt_mem_nhds hε)] with t (ht : s.r t < ε)
  intro e z he hz
  apply hP
  rw [Prod.dist_eq, max_lt_iff]
  simpa using And.intro (he.trans_lt ht) (hz.trans_lt ht)

lemma support (ht : 0 < t) {e} (h : s.d (e / s.w t) ≠ 0) :
    |e| ≤ s.w t := by
  have h' := s.hd.support _ h
  rwa [abs_div, abs_of_pos (s.w_pos ht), div_le_one (s.w_pos ht)] at h'

def mask (t z : ℝ) := smoothTransition (s.r t / z - 1)

lemma mask_zero (ht : 0 < t) {z} (hz : s.r t ≤ z) : s.mask t z = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one
    ((s.r_pos ht).trans_le hz)).mpr hz))

lemma mask_one {z} (hz : 0 < z) (h : 2 * z ≤ s.r t) : s.mask t z = 1 :=
  smoothTransition.one_of_one_le (by rarith [(le_div_iff₀ hz).mpr h])

/-- The mask with power weight. -/
def weight (t z : ℝ) := z ^ (s.p - 3) * s.mask t z

lemma abs_weight_le (t z : ℝ) : |s.weight t z| ≤ |z ^ (s.p - 3)| := by
  rw [weight, mask, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)

/-- Near stress kernel. -/
def kernel {E : Type*} [SMul ℝ E] (K : ℝ × ℝ → E) (t x z : ℝ) : E :=
  (s.weight t z * s.d (energy x z / s.w t)) • K (energy x z, z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ × ℝ → E}

def near (K : ℝ × ℝ → E) (t x : ℝ) : E :=
  ∫ z in (0 : ℝ)..s.r t, s.kernel K t x z

lemma kernel_zero (K : ℝ × ℝ → E) (t x : ℝ) : s.kernel K t x 0 = 0 := by
  rw [kernel, weight, Real.zero_rpow s.p3.ne', zero_mul, zero_mul, zero_smul]

lemma bound_kernel (hK : ContinuousAt K (0, 0)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ x z, |z| ≤ s.r t →
      ‖s.kernel K t x z‖ ≤ |z ^ (s.p - 3)| * C := by
  obtain ⟨D, hD, hd⟩ := s.hd.bounded
  let M := ‖K (0, 0)‖ + 1
  have hk := hK.norm.eventually (gt_mem_nhds (a := M) (lt_add_one _))
  refine ⟨D * M, by unfold M; positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, s.tiny_rect hk] with t ht h
  intro x z hz
  rw [kernel, norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
  refine mul_le_mul (s.abs_weight_le ..) ?_ (by positivity) (abs_nonneg _)
  by_cases he : s.d (energy x z / s.w t) = 0
  · rw [he, abs_zero, zero_mul]; unfold M; positivity
  · exact mul_le_mul (hd _) (h _ _ ((s.support ht.1 he).trans (s.w_le ht)) hz).le (norm_nonneg _) hD

theorem continuous_kernel (hK : ContDiffAt ℝ 0 K (0, 0)) :
    ∀ᶠ t in 𝓝[>] 0, Continuous (Function.uncurry (s.kernel K t)) := by
  obtain ⟨C, _, hb⟩ := s.bound_kernel hK.continuousAt
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hb, s.tiny_rect (hK.eventually (by decide))]
    with t ht hbound c
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, z⟩
  by_cases hz' : s.r t < |z|
  · refine (continuousAt_const (y := (0 : E))).congr ?_
    have ea : ContinuousAt (fun a : ℝ × ℝ => |a.2|) (x, z) := continuousAt_snd.abs
    filter_upwards [ea.eventually (lt_mem_nhds hz')] with a (ha : s.r t < |a.2|)
    have hm : s.mask t a.2 = 0 := by
      apply smoothTransition.zero_of_nonpos
      apply sub_nonpos.mpr
      apply le_trans (le_abs_self _)
      rw [abs_div, abs_of_pos (s.r_pos ht.1)]
      exact (div_le_one ((s.r_pos ht.1).trans ha)).mpr ha.le
    rw [Function.uncurry, kernel, weight, hm, mul_zero, zero_mul, zero_smul]
  -- For z=0 squeeze to zero. For z≠0 we need only worry
  -- about |e| ≤ r.
  have hz := le_of_not_gt hz'
  by_cases h0 : z = 0
  · subst z
    rw [ContinuousAt]
    unfold Function.uncurry
    rw [s.kernel_zero]
    have h : Continuous (fun a : ℝ × ℝ => |a.2 ^ (s.p - 3)| * C) :=
      (((Real.continuous_rpow_const s.p3.le).comp continuous_snd).abs).mul continuous_const
    have ht' := h.continuousAt (x := (x, 0))
    rw [ContinuousAt, Real.zero_rpow s.p3.ne', abs_zero, zero_mul] at ht'
    refine squeeze_zero_norm' ?_ ht'
    have ea : ContinuousAt (fun a : ℝ × ℝ => |a.2|) (x, 0) := continuousAt_snd.abs
    filter_upwards [ea.eventually (gt_mem_nhds (a := s.r t) (by simpa using s.r_pos ht.1))]
      with a (ha : |a.2| < s.r t)
    exact hbound a.1 a.2 ha.le
  unfold Function.uncurry kernel
  have ce : ContinuousAt (Function.uncurry energy) (x, z) :=
    (((continuousAt_snd.pow 2).div_const 2).sub continuousAt_fst).div continuousAt_snd h0
  by_cases he : |energy x z| ≤ s.r t
  · have cw : ContinuousAt (s.weight t) z := (Real.continuous_rpow_const s.p3.le).continuousAt.mul
      (smoothTransition.continuous.continuousAt.comp
        ((continuousAt_const.div continuousAt_id h0).sub continuousAt_const))
    exact ((cw.comp continuousAt_snd).mul (s.hd.cd.continuous.continuousAt.comp
      (ce.div_const _))).smul (ContinuousAt.comp (f := fun a : ℝ × ℝ => (energy a.1 a.2, a.2))
        (c _ _ he hz).continuousAt (ce.prodMk continuousAt_snd))
  · refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [ce.abs.eventually (lt_mem_nhds (not_le.mp he))] with a
      (ha : s.r t < |energy a.1 a.2|)
    have : s.d (energy a.1 a.2 / s.w t) = 0 :=
      not_ne_iff.mp fun h => ha.not_ge ((s.support ht.1 h).trans (s.w_le ht))
    rw [this, mul_zero, zero_smul]

theorem continuous_near (hK : ContDiffAt ℝ 0 K (0, 0)) :
    ∀ᶠ t in 𝓝[>] 0, Continuous (s.near K t) :=
  (s.continuous_kernel hK).mono fun _ h =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

variable {a b x z : ℝ}

lemma back_bound {e} (he : |e| ≤ s.r t) (hz : |z| ≤ s.r t) :
    |back e z| ≤ 2 * s.r t ^ 2 := by
  apply (abs_sub _ _).trans
  rw [abs_div, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rarith [pow_le_pow_left₀ (abs_nonneg _) hz 2, mul_self_nonneg (s.r t),
    mul_le_mul he hz (abs_nonneg _) ((abs_nonneg _).trans he)]

lemma kernel_support (ht : t ∈ Ioc (0 : ℝ) 1) (hz : z ∈ Ioc 0 (s.r t))
    (h : s.kernel K t x z ≠ 0) :
    |energy x z| ≤ s.w t ∧ |x| ≤ 2 * s.r t ^ 2 := by
  have he : s.d (energy x z / s.w t) ≠ 0 :=
    fun e => h (by rw [kernel, e, mul_zero, zero_smul])
  refine ⟨s.support ht.1 he, ?_⟩
  rw [← back_energy x hz.1.ne']
  exact s.back_bound ((s.support ht.1 he).trans (s.w_le ht)) (by rw [abs_of_pos hz.1]; exact hz.2)

theorem near_zero (ht : t ∈ Ioc (0 : ℝ) 1) (hx : 2 * s.r t ^ 2 < |x|) :
    s.near K t x = 0 := by
  unfold near
  apply Eq.trans _ (intervalIntegral.integral_zero (a := (0 : ℝ)) (b := s.r t) (μ := volume))
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => ?_)
  rw [uIoc_of_le (s.r_pos ht.1).le] at hz
  exact not_ne_iff.mp fun h => hx.not_ge (s.kernel_support ht hz h).2

private lemma norm_small {C : ℝ} {f : ℝ → E} (ht : 0 < t)
    (h : ∀ z ∈ Ioc 0 (s.r t), ‖f z‖ ≤ C) :
    ‖∫ z in (0 : ℝ)..s.r t, f z‖ ≤ C * s.r t := by
  rw [← uIoc_of_le (s.r_pos ht).le] at h
  simpa only [sub_zero, abs_of_pos (s.r_pos ht)] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

private lemma factor_le (hz : z ∈ Ioc 0 (s.r t)) :
    |z ^ (s.p - 3)| ≤ (s.r t) ^ (s.p - 3) := by
  rw [abs_of_pos (Real.rpow_pos_of_pos hz.1 _)]
  exact Real.rpow_le_rpow hz.1.le hz.2 s.p3.le

private lemma trim {f : ℝ → E} {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (h : ∀ x ∈ Icc a b, f x ≠ 0 → x ∈ Icc c d) :
    (∫ x in a..b, f x) = ∫ x in c..d, f x := by
  rw [intervalIntegral.integral_of_le (hac.trans (hcd.trans hdb)),
    intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc hac hdb) fun x hx => not_ne_iff.mp fun h' => hx.2 (h x hx.1 h')

/-- Density in variables z and e. -/
def label (K : ℝ × ℝ → E) (t z e : ℝ) : E :=
  z • s.kernel K t (back e z) z

lemma label_eq (K : ℝ × ℝ → E) (t z e : ℝ) :
    s.label K t z e = (z * s.weight t z * s.d (e / s.w t)) • K (e, z) := by
  by_cases h : z = 0
  · simp [h, label]
  · rw [label, kernel, energy_back _ h, smul_smul, ← mul_assoc]

theorem swap (hK : ContDiffAt ℝ 0 K (0, 0)) (ha : a < 0) (hb : 0 < b)
    (P : ℝ → Prop) [DecidablePred P] (hp : MeasurableSet {x | P x}) :
    ∀ᶠ t in 𝓝[>] 0,
      (∫ x in a..b, if P x then s.near K t x else 0) =
        ∫ z in (0 : ℝ)..s.r t, ∫ e in -s.w t..s.w t,
          if P (back e z) then s.label K t z e else 0 := by
  have c : Continuous (Function.uncurry back) :=
    ((continuous_snd.pow 2).div_const 2).sub (continuous_fst.mul continuous_snd)
  have h : ∀ᶠ u : ℝ × ℝ in 𝓝 (0, 0), back u.1 u.2 ∈ Icc a b :=
    c.continuousAt (show Icc a b ∈ 𝓝 _ by simpa [back] using Icc_mem_nhds ha hb)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, s.continuous_kernel hK, s.tiny_rect h] with t ht hc hr
  refine (intervalIntegral.integral_congr ?_).trans ((rectangle_swap
    (ha.trans hb).le (s.r_pos ht.1).le hc (fun x _ => P x) (measurable_fst hp)).trans ?_)
  · intro x _
    by_cases hx : P x <;> simp [hx, near]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => ?_)
  rw [uIoc_of_le (s.r_pos ht.1).le] at hz
  have hw : |s.w t| ≤ s.r t := by rw [abs_of_pos (s.w_pos ht.1)]; exact s.w_le ht
  have hz' : |z| ≤ s.r t := by rw [abs_of_pos hz.1]; exact hz.2
  have hmono : Antitone (fun e => back e z) :=
    fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_right h hz.1.le) _
  rw [trim (hr _ _ hw hz').1 (hmono (neg_le_self (s.w_pos ht.1).le))
    (hr _ _ ((abs_neg (s.w t)).symm ▸ hw) hz').2]
  · have e := intervalIntegral.smul_integral_comp_mul_add (a := -s.w t) (b := s.w t)
      (fun x => if P x then s.kernel K t x z else 0) (-z) (z ^ 2 / 2)
    simp_rw [show ∀ v, -z * v + z ^ 2 / 2 = back v z by intro; unfold back; rarith] at e
    rw [intervalIntegral.integral_symm, ← e, neg_smul, neg_neg,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    split
    · rfl
    · rw [smul_zero]
  · intro x _ hx
    have h' : s.kernel K t x z ≠ 0 := fun he => hx (by rw [he, ite_self])
    have hi := abs_le.mp (s.kernel_support ht hz h').1
    rw [← back_energy x hz.1.ne']
    exact ⟨hmono hi.2, hmono hi.1⟩

private lemma jnorm_slice {m : ℕ} (hK : ContDiffAt ℝ m K (x, z)) :
    jnorm m (fun e => K (e, z)) x ≤ jnorm m K (x, z) := by
  let L := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun e => by simp [L, Prod.norm_def]
  have e (u : ℝ) : L u + (0, z) = (u, z) := by simp [L]
  have hc : ContDiffAt ℝ m (fun y => K (y + (0, z))) (L x) :=
    ContDiffAt.comp (f := fun y => y + (0, z)) _ (g := K) (by rwa [e])
      (contDiffAt_id.add contDiffAt_const)
  have h := jnorm_comp_clm L hc
  rw [max_eq_left hL, one_pow, one_mul, jnorm_comp_add_right] at h
  simpa only [e] using h

variable [CompleteSpace E]

theorem through (hK : ContDiffAt ℝ 6 K (0, 0)) (ha : a < 0) (hb : 0 < b) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0,
      ‖∫ x in a..b, s.near K t x‖ ≤ C * s.err t := by
  let M := jnorm 6 K (0, 0) + 1
  have hM := add_nonneg (jnorm_nonneg 6 K (0, 0)) zero_le_one
  obtain ⟨C, hC, h⟩ := s.hd5.estimate (E := E) hM
  have hj := hK.continuousAt_jnorm.eventually (gt_mem_nhds (a := M) (lt_add_one _))
  refine ⟨C, hC, ?_⟩
  filter_upwards [s.swap (hK.of_le (by decide)) ha hb (fun _ => True) MeasurableSet.univ,
    Ioc_mem_nhdsGT zero_lt_one,
    s.tiny_rect ((hK.eventually (by decide)).and hj)] with t e ht hc
  simp only [ite_true] at e
  rw [e]
  have hr := s.r_pos ht.1
  apply le_trans _ (mul_le_mul_of_nonneg_left (s.cost_near ht) hC)
  rw [show s.p + 6 = s.p - 3 + (9 : ℕ) by push_cast; rarith, Real.rpow_add hr, Real.rpow_natCast,
    show C * ((s.r t) ^ (s.p - 3) * (s.r t) ^ 9) =
      (s.r t * (s.r t) ^ (s.p - 3) * (C * (s.r t) ^ 7)) * s.r t by rarith]
  refine s.norm_small ht.1 fun z hz => ?_
  simp only [label_eq]
  simp_rw [← smul_smul (z * _), intervalIntegral.integral_smul, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · rw [abs_mul, abs_of_pos hz.1]
    exact mul_le_mul hz.2 ((s.abs_weight_le ..).trans (s.factor_le hz)) (abs_nonneg _) hr.le
  · apply (h (s.w_pos ht.1) _ ?_).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (s.w_pos ht.1).le (s.w_le ht) _) hC)
    intro u hu
    obtain ⟨cd, hj'⟩ := hc u z ((abs_le.mpr hu).trans (s.w_le ht))
      (by rw [abs_of_pos hz.1]; exact hz.2)
    exact ⟨cd.comp (f := fun x => (x, z)) _ (contDiffAt_id.prodMk contDiffAt_const),
      (jnorm_slice cd).trans hj'.le⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem near_post (hK : ContDiffAt ℝ 0 K (0, 0)) (W : ℝ → E →L[ℝ] F) :
    ∀ᶠ t in 𝓝[>] 0, ∀ x, W x (s.near K t x) =
      s.near (fun u => W (back u.1 u.2) (K u)) t x := by
  filter_upwards [s.continuous_kernel hK, self_mem_nhdsWithin] with t hc (ht : 0 < t)
  intro x
  have c : Continuous (s.kernel K t x) := hc.comp (continuous_const.prodMk continuous_id)
  rw [near, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (c.intervalIntegrable ..)]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => ?_)
  rw [uIoc_of_le (s.r_pos ht).le] at hz
  rw [kernel, kernel, back_energy _ hz.1.ne', map_smul]

lemma extract {f : ℝ → E} {m : ℕ} (hf : ContDiffAt ℝ (m + 1) f 0) :
    ∃ g : ℝ → E, ContDiffAt ℝ m g 0 ∧ g 0 = deriv f 0 ∧
      ∀ x, f x = f 0 + x • g x := by
  have hd : ContDiffAt ℝ m (segDeriv f 0) 0 := by
    unfold segDeriv
    refine ContDiffAt.integral (r₀ := fun p : ℝ × ℝ => fderiv ℝ f (AffineMap.lineMap 0 p.1 p.2))
      contDiffAt_const contDiffAt_const (fun t _ => ?_) (by simp)
    simp only [AffineMap.lineMap_apply_module', sub_zero, add_zero, smul_eq_mul]
    refine ContDiffAt.comp _ (g := fderiv ℝ f) ?_ (contDiffAt_snd.mul contDiffAt_fst)
    simpa only [mul_zero] using hf.fderiv_right (m := m) le_rfl
  let g x := if x = 0 then deriv f 0 else x⁻¹ • (f x - f 0)
  have eq (x) : f x = f 0 + x • g x := by
    by_cases h : x = 0
    · simp [h]
    · simp [g, h, smul_inv_smul₀]
  refine ⟨g, (hd.clm_apply (contDiffAt_const (c := 1))).congr_of_eventuallyEq ?_,
    by simp [g], eq⟩
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((hf.of_le (show (1 : ℕ∞ω) ≤ _ by exact le_add_self)).eventually (by decide))
  filter_upwards [Metric.ball_mem_nhds 0 hr] with x hx
  have e := segDeriv_apply_sub (u := 0) (v := x) (Φ := f) (fun z hz => h
    ((convex_ball _ _).segment_subset (Metric.mem_ball_self hr) hx hz))
  rw [sub_zero] at e
  by_cases hx : x = 0
  · simp [hx, g, segDeriv_self]
  · unfold g
    rw [ite_eq_right hx, ← e, ← map_smul, smul_eq_mul, inv_mul_cancel₀ hx]

variable {W : ℝ → E →L[ℝ] F}

lemma cd_back {n : ℕ∞ω} :
    ContDiffAt ℝ n (Function.uncurry back) (0, 0) :=
  ((contDiffAt_snd.pow 2).div_const _).sub (contDiffAt_fst.mul contDiffAt_snd)

/-- Through moment: no response at the steering scale. -/
theorem weighted_through (hK : ContDiffAt ℝ 6 K (0, 0))
    (ha : a < 0) (hb : 0 < b) (hW : ContDiffAt ℝ 6 W 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0,
      ‖∫ x in a..b, W x (s.near K t x)‖ ≤ C * s.err t := by
  have hc : ContDiffAt ℝ 6 (fun u : ℝ × ℝ => W (back u.1 u.2) (K u)) (0, 0) :=
    (ContDiffAt.comp (g := W) _ (by simpa [back] using hW) cd_back).clm_apply hK
  obtain ⟨C, hC, h⟩ := s.through hc ha hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, s.near_post (hK.of_le (by decide)) W] with t ht he
  simp_rw [he]
  exact ht

end Pulse

/-!
## The rest of the stress integral

We now estimate the **far** piece (outside the z cutoff). It only occurs in
the positive-potential bridge. At fixed radius, the energy dependence is
smooth to arbitrary order; no differentiated radial coefficients are
necessary. To control this uniformly, write the angular drift and
brightness propagator using regularized integrals with bounded weights,
then use Taylor at the scaled label v = e/r.

Here are the hypotheses (`Fits`). At each y in the radial
chart (x=q(y)) the stress is ∫_{z>0} f(z) dz with f continuous,
supported in |e|≤w. We need the near formula to be valid (i.e.,
for z≤r, f equals the model integrand without cutoff).
For x>r²/16 we also require

    f(z) = z^{p-3} d(e/w) F(R,e,z,C(e))

with F smooth. Here R is a bounded parameter, and C is the cost pair
for the bridge crossing from y to the launching seam (`meter`).
The potential q must stay above r²/16 on the segment; its sup,
the absolute value of the radial weight and the segment length
must be bounded.
Both formulas express ray transfer; `Flight` will give these costs
their meaning.

Conclusion (`remainder`): the far piece (stress minus near) is
uniformly O(err), vanishing for x≤0.

* For x≤r²/16 it's zero by support.
* Otherwise integrate in v=e/r. Using `plus` and `disc` for
  the positive branch z=e+√(e²+2x) and the root itself,
  express the integrand as

      r (√x)^{p-3} d(v/t) charge(tag(r,x,R), v, C(rv)).

  This normalizes all momenta by √x (the tag keeps √x, r/√x, R).
  Now everything inside `charge` is smooth in (tag,v,cost),
  all tags stay bounded, and there is a similar normalized formula
  for C(rv) using local √q (see `unitToll`).
  By `jet_quadrature` below, the charge composed with cost is
  uniformly smooth in v on [-t,t]. Thus `Cancel.estimate` gains
  t^{k+2} or better.
-/

/-! ## Uniform jet bounds with parameters obtained by quadrature -/

section

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k : ℕ}

/- Goal (`jet_quadrature`): uniform smoothness in v for expressions

    A(x, v, ∫ f(v, g(u)) du)

with (x, v, range of g) in a compact box, A and f smooth,
uniformly bounded interval length, g continuous.
Factor the integral through v ↦ f(v,·) in a sup-norm space. -/

private lemma jet_compact {f : E → F} (hf : ContDiff ℝ k f) {K : Set E} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, jnorm k f x ≤ C := by
  obtain ⟨C, h⟩ := hK.exists_bound_of_continuousOn
    (f := jnorm k f) (fun _ _ => hf.contDiffAt.continuousAt_jnorm.continuousWithinAt)
  exact ⟨max C 0, le_max_right .., fun x hx => le_trans (le_abs_self _) ((h x hx).trans
    (le_max_left ..))⟩

private lemma jet_integral [ProperSpace E] {f : ℝ × E → F}
    (hf : ContDiff ℝ k f) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M, 0 ≤ M ∧ ∀ (a b : ℝ), |b - a| ≤ B → ∀ g : ℝ → E,
      ContinuousOn g (uIcc a b) → (∀ u ∈ uIcc a b, ‖g u‖ ≤ B) →
      let I := fun v => ∫ u in a..b, f (v, g u)
      ContDiff ℝ k I ∧ ∀ v, |v| ≤ 1 → jnorm k I v ≤ M := by
  let K := Metric.closedBall (0 : E) B
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let γ : C(K, E) := ⟨_, continuous_subtype_val⟩
  let h (v : ℝ) := ContinuousMap.mkD (fun x => f (v, γ x)) 0
  have hc : ContDiff ℝ k h :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_mkD (fun _ => hf.contDiffAt) (by simp)
  have he (v) (x : K) : h v x = f (v, x) := by
    rw [show h v = _ from ContinuousMap.mkD_of_continuous
      (hf.continuous.comp (continuous_const.prodMk γ.continuous))]
    rfl
  obtain ⟨C, hC, hj⟩ := jet_compact hc (isCompact_Icc (a := -1) (b := 1))
  refine ⟨B * C, by positivity, ?_⟩
  intro a b hab g cg bg
  let p := projIcc _ _ (inf_le_sup (a := a) (b := b))
  let q (u : ℝ) : K := ⟨g (p u), by simpa [K] using bg _ (p u).property⟩
  have cq : Continuous q := (cg.domRestrict.comp continuous_projIcc).subtype_mk _
  have hi (l : C(K, F)) : IntervalIntegrable (fun u => l (q u)) volume a b :=
    (l.continuous.comp cq).intervalIntegrable ..
  let L : C(K, F) →ₗ[ℝ] F :=
    { toFun := fun l => ∫ u in a..b, l (q u)
      map_add' := fun l m => intervalIntegral.integral_add (hi l) (hi m)
      map_smul' := fun c l => intervalIntegral.integral_smul c (fun u => l (q u)) }
  have hL (l) : ‖L l‖ ≤ B * ‖l‖ := by
    rw [mul_comm]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u _ => l.norm_coe_le_norm (q u))).trans
        (mul_le_mul_of_nonneg_left hab (norm_nonneg _))
  let T := L.mkContinuous B hL
  intro I
  have e : I = T ∘ h := by
    funext v
    change _ = ∫ u in a..b, h v (q u)
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [he]
    simp [q, p, projIcc_of_mem _ hu]
  rw [e]
  exact ⟨T.contDiff.comp hc, fun v hv =>
    (jnorm_clm_comp_of_le T hc.contDiffAt (T.opNorm_le_bound hB hL)).trans
      (mul_le_mul_of_nonneg_left (hj v (abs_le.mp hv)) hB)⟩

private lemma jet_quadrature [ProperSpace E] [ProperSpace F] [ProperSpace G]
    {f : ℝ × E → F} {A : G × ℝ × F → H}
    (hf : ContDiff ℝ k f) (hA : ContDiff ℝ k A) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M, 0 ≤ M ∧ ∀ (a b : ℝ), |b - a| ≤ B → ∀ g : ℝ → E,
      ContinuousOn g (uIcc a b) → (∀ u ∈ uIcc a b, ‖g u‖ ≤ B) →
      ∀ x, ‖x‖ ≤ B →
      let J := fun v => A (x, v, ∫ u in a..b, f (v, g u))
      ContDiff ℝ k J ∧ ∀ v, |v| ≤ 1 → jnorm k J v ≤ M := by
  obtain ⟨M, hM, h⟩ := jet_integral hf hB
  have c : ContDiff ℝ k (@id ℝ) := contDiff_id
  obtain ⟨N, _, hN⟩ := jet_compact c (isCompact_Icc (a := -1) (b := 1))
  let D := max B (max N M)
  obtain ⟨L, hL, h'⟩ := jet_compact hA (isCompact_closedBall 0 D)
  refine ⟨k.factorial * L * max 1 D ^ k, by positivity, ?_⟩
  intro a b hab g cg bg x hx
  let I := fun v => ∫ u in a..b, f (v, g u)
  have ⟨ci, hi⟩ := h a b hab g cg bg
  let P (v) := (x, v, I v)
  have cp : ContDiff ℝ k P := contDiff_const.prodMk (contDiff_id.prodMk ci)
  refine ⟨hA.comp cp, fun v hv => ?_⟩
  have hp : jnorm k P v ≤ D := by
    change jnorm k (fun v => (x, id v, I v)) v ≤ D
    rw [jnorm_prodMk contDiffAt_const ((c.prodMk ci).contDiffAt),
      jnorm_prodMk c.contDiffAt ci.contDiffAt, jnorm_const]
    exact max_le_max hx (max_le_max (hN v (abs_le.mp hv)) (hi v hv))
  apply (jnorm_comp hA.contDiffAt cp.contDiffAt).trans
  have hv' : P v ∈ Metric.closedBall 0 D := by
    simpa using (norm_le_jnorm k P v).trans hp
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h' _ hv') (by positivity))
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl hp) _) (by positivity) (by positivity)

end

/-! ## Bridge change of variables -/

variable {x z : ℝ}

lemma pos_disc (hx : 0 < x) (e) : 0 < disc x e := disc_pos (by positivity)

lemma back_plus (hx : 0 < x) (e) : back e (plus x e) = x := by
  simpa only [energy_plus_of_pos hx] using back_energy x (plus_pos_of_pos hx e).ne'

lemma plus_energy_pos (hx : 0 < x) (hz : 0 < z) : plus x (energy x z) = z :=
  plus_energy hz.ne' (energy_lt hx.le hz).le

lemma deriv_plus_snd (hx : 0 < x) (e) :
    HasDerivAt (plus x) (plus x e / disc x e) e :=
  deriv_plus_const (by positivity)

lemma plus_mono (hx : 0 < x) : Monotone (plus x) := by
  apply monotone_of_deriv_nonneg (fun e => (deriv_plus_snd hx e).differentiableAt)
  intro e
  rw [(deriv_plus_snd hx _).deriv]
  exact div_nonneg (plus_pos_of_pos hx e).le (pos_disc hx e).le

lemma deriv_plus_fst (hx : 0 < x) (e) :
    HasDerivAt (fun y => plus y e) (1 / disc x e) x := by
  simpa using deriv_plus (hasDerivAt_id' x) (hasDerivAt_const x e) (by positivity)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {u : E} {n : ℕ∞ω}

lemma cd_disc (hf : ContDiffAt ℝ n f u) (hg : ContDiffAt ℝ n g u) (hp : 0 < f u) :
    ContDiffAt ℝ n (fun v => disc (f v) (g v)) u :=
  contDiffAt_disc hf hg (by positivity)

lemma cd_plus (hf : ContDiffAt ℝ n f u) (hg : ContDiffAt ℝ n g u) (hp : 0 < f u) :
    ContDiffAt ℝ n (fun v => plus (f v) (g v)) u :=
  contDiffAt_plus hf hg (by positivity)

end

private lemma disc_norm (hx : 0 < x) (e) :
    disc x (√x * e) = √x * disc 1 e := by
  unfold disc
  rw [mul_pow, Real.sq_sqrt hx.le, ← Real.sqrt_mul hx.le]
  congr 1
  rarith

private lemma plus_norm (hx : 0 < x) (e) :
    plus x (√x * e) = √x * plus 1 e := by rw [plus, disc_norm hx, ← mul_add, plus]

/-! ## Bridge cost and payload parameters -/

abbrev Cost := ℝ × ℝ

/-- Arguments: R, energy, z, cost pair (log gain, angle). -/
abbrev Keys := ℝ × ℝ × ℝ × Cost

/-- Rate of change of the regularized cost along a ray,
using y as parameter. The weight is (q'-κ)/(κ q). -/
def toll (x ρ e : ℝ) : Cost :=
  ρ • (1 - e / disc x e, -x / disc x e)

def meter (q ρ : ℝ → ℝ) (a b e : ℝ) : Cost :=
  ∫ u in a..b, toll (q u) (ρ u) e

lemma cd_toll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} {u : E} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f u) (hg : ContDiffAt ℝ n g u) (hh : ContDiffAt ℝ n h u)
    (hp : 0 < f u) :
    ContDiffAt ℝ n (fun v => toll (f v) (g v) (h v)) u :=
  hg.smul ((contDiffAt_const.sub (hh.div (cd_disc hf hh hp) (pos_disc hp _).ne')).prodMk
    (hf.neg.div (cd_disc hf hh hp) (pos_disc hp _).ne'))

namespace Pulse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : Pulse) {t : ℝ}

/-- Expected radial stress integrand with the payload specified
(already angular averaged). -/
def dose (t e z : ℝ) (w : E) : E :=
  (z ^ (s.p - 3) * s.d (e / s.w t)) • w

/-- Information along the bridge from the current y to the seam when
the far piece might be active. -/
structure Span (B t : ℝ) (q ρ : ℝ → ℝ) (a b R : ℝ) : Prop where
  abs_R : |R| ≤ B
  length : |b - a| ≤ B
  cq : ContinuousOn q (uIcc a b)
  cρ : ContinuousOn ρ (uIcc a b)
  qb (y) : y ∈ uIcc a b → q y ≤ B
  ρb (y) : y ∈ uIcc a b → |ρ y| ≤ B
  lower (y) : y ∈ uIcc a b → (s.r t) ^ 2 / 16 < q y

structure Fits (B : ℝ) (K : ℝ × ℝ → E) (F : Keys → E) (t x : ℝ)
    (f : ℝ → E) : Prop where
  cont : Continuous f
  support (z : ℝ) : 0 < z → f z ≠ 0 → |energy x z| ≤ s.w t
  small (e z : ℝ) : 0 < z → z ≤ s.r t → |e| ≤ s.w t → energy x z = e →
    f z = s.dose t e z (K (e, z))
  far : (s.r t) ^ 2 / 16 < x →
    ∃ q ρ a b R, q a = x ∧ s.Span B t q ρ a b R ∧
      ∀ e z, 0 < z → |e| ≤ s.w t → energy x z = e →
        f z = s.dose t e z (F (R, e, z, meter q ρ a b e))

variable {s} {B : ℝ} {K : ℝ × ℝ → E} {F : Keys → E} {f : ℝ → E}

private lemma Fits.masked (hf : s.Fits B K F t x f) (ht : 0 < t) (hz : 0 < z) :
    s.kernel K t x z = s.mask t z • f z := by
  rw [kernel, weight]
  rcases le_total (s.r t) z with h | h
  · rw [s.mask_zero ht h, mul_zero, zero_mul, zero_smul, zero_smul]
  by_cases he : |energy x z| ≤ s.w t
  · rw [hf.small _ _ hz h he rfl, dose, smul_smul, mul_comm (z ^ _), mul_assoc]
  have hd : s.d (energy x z / s.w t) = 0 := not_ne_iff.mp fun hn => he (s.support ht hn)
  have hz' : f z = 0 := not_ne_iff.mp fun hn => he (hf.support z hz hn)
  rw [hd, hz', mul_zero, zero_smul, smul_zero]

private lemma near_eq (ht : 0 < t) :
    s.near K t x = ∫ z in Ioi (0 : ℝ), s.kernel K t x z := by
  rw [near, intervalIntegral.integral_of_le (s.r_pos ht).le]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro z hz
  have h : s.r t ≤ z := le_of_not_gt fun h => hz.2 ⟨hz.1, h.le⟩
  rw [kernel, weight, s.mask_zero ht h, mul_zero, zero_mul, zero_smul]

private lemma Fits.exact_small (hf : s.Fits B K F t x f)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 16)) (hx : x ≤ (s.r t) ^ 2 / 16) :
    (∫ z in Ioi (0 : ℝ), f z) = s.near K t x := by
  rw [near_eq ht.1]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) => ?_
  rw [hf.masked ht.1 hz]
  by_cases h : f z = 0
  · rw [h, smul_zero]
  have hr := s.r_pos ht.1
  have he : energy x z ≤ s.r t / 16 := by
    apply le_trans ((le_abs_self _).trans (hf.support z hz h))
    unfold w
    rarith [mul_le_mul_of_nonneg_right ht.2 hr.le]
  have hz' : 2 * z ≤ s.r t := by
    apply le_of_not_gt
    intro hgt
    have h0 := (div_le_iff₀ hz).mp he
    rarith [h0, hx, mul_lt_mul_of_pos_right hgt hz, mul_lt_mul_of_pos_right hgt hr,
      sq_nonneg (s.r t)]
  rw [s.mask_one hz hz', one_smul]

private lemma Fits.difference (hf : s.Fits B K F t x f)
    (ht : 0 < t) (hx : 0 < x) (hc : Continuous (s.kernel K t x)) :
    (∫ z in Ioi (0 : ℝ), f z) - s.near K t x =
      ∫ v in -t..t,
        let e := s.r t * v
        let z := plus x e
        (s.r t * (z / disc x e)) • ((1 - s.mask t z) • f z) := by
  have trim (g : ℝ → E) (hg : ∀ z, 0 < z → f z = 0 → g z = 0) :
      (∫ z in Ioi (0 : ℝ), g z) =
        ∫ z in plus x (-s.w t)..plus x (s.w t), g z := by
    rw [intervalIntegral.integral_of_le (plus_mono hx (neg_le_self (s.w_pos ht).le)),
      ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hz => (plus_pos_of_pos hx _).trans_le hz.1)
    intro z hz
    apply hg z hz.1
    by_contra hn
    apply hz.2
    have h := abs_le.mp (hf.support z hz.1 hn)
    rw [← plus_energy_pos hx hz.1]
    exact ⟨plus_mono hx h.1, plus_mono hx h.2⟩
  rw [near_eq ht, trim f (fun _ _ => id),
    trim (s.kernel K t x) (fun z hz he => by rw [hf.masked ht hz, he, smul_zero]),
    ← intervalIntegral.integral_sub (hf.cont.intervalIntegrable ..) (hc.intervalIntegrable ..)]
  rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f' := fun e => plus x e / disc x e)
    (fun e _ => (deriv_plus_snd hx e).continuousAt.continuousWithinAt)
    (fun e _ => deriv_plus_snd hx e)
    (fun e _ => div_nonneg (plus_pos_of_pos hx e).le (pos_disc hx e).le),
    show s.w t = s.r t * t from mul_comm _ _, ← mul_neg,
    ← intervalIntegral.smul_integral_comp_mul_left, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  dsimp only [Function.comp_apply]
  rw [hf.masked ht (plus_pos_of_pos hx _), sub_smul, one_smul, smul_smul]

/-! ## Uniform normalized bridge integrand -/

-- length, ratio r/length, weight (or R in charge)

private abbrev Tag := ℝ × ℝ × ℝ

private def tag (r x w : ℝ) : Tag := (√x, r / √x, w)

private def unitToll (v : ℝ × Tag) : Cost :=
  let e := v.2.2.1 * v.1
  v.2.2.2 • (1 - e / disc 1 e, -v.2.1 / disc 1 e)

private lemma unitToll_cd {n : ℕ∞ω} : ContDiff ℝ n unitToll := by
  refine contDiff_iff_contDiffAt.mpr fun v => ?_
  have h : ContDiffAt ℝ n (fun v : ℝ × Tag => v.2.2.1 * v.1) v :=
    contDiffAt_snd.snd.fst.mul contDiffAt_fst
  have hg := cd_disc contDiffAt_const h zero_lt_one
  exact contDiffAt_snd.snd.snd.smul ((contDiffAt_const.sub
    (h.div hg (pos_disc zero_lt_one _).ne')).prodMk
      (contDiffAt_snd.fst.neg.div hg (pos_disc zero_lt_one _).ne'))

private lemma ratio_mul (hx : 0 < x) (r v : ℝ) : √x * (r / √x * v) = r * v := by
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]

private lemma unitToll_eq (hx : 0 < x) (r v w : ℝ) :
    unitToll (v, tag r x w) = toll x w (r * v) := by
  rw [toll, ← ratio_mul hx, disc_norm hx,
    mul_div_mul_left _ _ (by positivity : √x ≠ 0)]
  rw [show -x = √x * -√x by rw [mul_neg, Real.mul_self_sqrt hx.le],
    mul_div_mul_left _ _ (by positivity : √x ≠ 0)]
  rfl

private def charge (p : ℝ) (F : Keys → E) (a : Tag × ℝ × Cost) : E :=
  let u := a.1.2.1 * a.2.1
  let z := plus 1 u
  let m := smoothTransition (a.1.2.1 / z - 1)
  (z / disc 1 u * (1 - m) * z ^ (p - 3)) • F (a.1.2.2, a.1.1 * u, a.1.1 * z, a.2.2)

private lemma charge_cd (p : ℝ) {n : ℕ} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (charge p F) := by
  refine contDiff_iff_contDiffAt.mpr fun a => ?_
  have h : ContDiffAt ℝ n (fun a : Tag × ℝ × Cost => a.1.2.1 * a.2.1) a :=
    contDiffAt_fst.snd.fst.mul contDiffAt_snd.fst
  have hz := cd_plus contDiffAt_const h zero_lt_one
  have hg := cd_disc contDiffAt_const h zero_lt_one
  have hp := (plus_pos_of_pos zero_lt_one (a.1.2.1 * a.2.1)).ne'
  have hm := smoothTransition.contDiff.comp_contDiffAt _
    ((contDiffAt_fst.snd.fst.div hz hp).sub (contDiffAt_const (c := 1)))
  exact (((hz.div hg (pos_disc zero_lt_one _).ne').mul (contDiffAt_const.sub hm)).mul
    (hz.rpow contDiffAt_const hp)).smul
      (hF.comp_contDiffAt _ (contDiffAt_fst.snd.snd.prodMk ((contDiffAt_fst.fst.mul h).prodMk
        ((contDiffAt_fst.fst.mul hz).prodMk contDiffAt_snd.snd))))

private lemma charge_eq (hx : 0 < x) (ht : 0 < t) (R v : ℝ) (c : Cost) :
    let e := s.r t * v
    let z := plus x e
    (s.r t * (z / disc x e)) • ((1 - s.mask t z) • s.dose t e z (F (R, e, z, c))) =
      (s.r t * (√x) ^ (s.p - 3)) • s.d (v / t) • charge s.p F (tag (s.r t) x R, v, c) := by
  have ed : s.r t * v / s.w t = v / t := by
    rw [w, mul_comm t, mul_div_mul_left _ _ (s.r_pos ht).ne']
  dsimp only [charge, tag]
  rw [dose, ed, ← ratio_mul hx (s.r t) v, plus_norm hx, disc_norm hx, mask,
    mul_div_mul_left _ _ (by positivity : √x ≠ 0), div_div,
    Real.mul_rpow (by positivity) (plus_pos_of_pos zero_lt_one _).le]
  simp only [smul_smul]
  congr 1
  ac_rfl

private lemma sqroot_le (hB : 4 ≤ B) (hx : x ≤ B) : √x ≤ B :=
  (Real.sqrt_le_left (by rarith [hB])).mpr (by
    rarith [hx, hB, sq_nonneg (B - 1)])

private lemma tag_bound (hB : 4 ≤ B) {r w : ℝ} (h₁ : r ^ 2 / 16 < x) (h₂ : x ≤ B) (hw : |w| ≤ B) :
    ‖tag r x w‖ ≤ B := by
  have hx : 0 < x := lt_of_le_of_lt (by positivity) h₁
  rw [tag, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  simp only [Real.norm_eq_abs]
  refine ⟨by rw [abs_of_pos (by positivity : 0 < √x)]; exact sqroot_le hB h₂,
    le_trans ?_ hB, hw⟩
  rw [abs_div, abs_of_pos (by positivity : 0 < √x), div_le_iff₀ (by positivity : 0 < √x)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hx.le]
  rarith [h₁]

variable (s)

/-- Uniform remainder on comparing the whole stress to the near model.
The remainder vanishes for x ≤ 0. -/
theorem remainder [CompleteSpace E] (hB : 4 ≤ B)
    (hK : ContDiffAt ℝ 0 K (0, 0)) (hF : ContDiff ℝ ∞ F) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0,
      ∀ x f, s.Fits B K F t x f →
      let T := ∫ z in Ioi (0 : ℝ), f z
      ‖T - s.near K t x‖ ≤ C * s.err t ∧ (x ≤ 0 → T = s.near K t x) := by
  have hb : 0 ≤ B := by rarith [hB]
  obtain ⟨M, hM, h⟩ := jet_quadrature (k := s.k + 1) unitToll_cd
    (charge_cd s.p (hF.of_le (by exact_mod_cast (le_top : (↑(s.k + 1) : ℕ∞) ≤ ⊤)))) hb
  obtain ⟨C, hC, hest⟩ := s.hd.estimate (E := E) hM
  refine ⟨B ^ (s.p - 3) * C, by positivity, ?_⟩
  filter_upwards [s.continuous_kernel hK, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16),
    Ioc_mem_nhdsGT zero_lt_one] with t hc ht' ht
  intro x f hf
  dsimp only
  rcases le_or_gt x ((s.r t) ^ 2 / 16) with hx | hx
  · rw [hf.exact_small ht' hx, sub_self, norm_zero]
    exact ⟨mul_nonneg (by positivity) (s.err_pos ht.1).le, fun _ => rfl⟩
  have xpos : 0 < x := lt_of_le_of_lt (by positivity) hx
  refine ⟨?_, fun hn => (xpos.not_ge hn).elim⟩
  -- x big enough; change variables.
  rw [hf.difference ht.1 xpos (hc.comp (continuous_const.prodMk continuous_id))]
  obtain ⟨q, ρ, a, b, R, e, hs, hF⟩ := hf.far hx
  have qp (u) (hu : u ∈ uIcc a b) : 0 < q u :=
    lt_of_le_of_lt (by positivity) (hs.lower _ hu)
  have hxb : x ≤ B := e ▸ hs.qb _ left_mem_uIcc
  let g := fun u => tag (s.r t) (q u) (ρ u)
  let X := tag (s.r t) x R
  have cg : ContinuousOn g (uIcc a b) :=
    hs.cq.sqrt.prodMk ((continuousOn_const.div hs.cq.sqrt
      (fun u hu => (Real.sqrt_pos.2 (qp u hu)).ne')).prodMk hs.cρ)
  let I := fun v => ∫ u in a..b, unitToll (v, g u)
  let J := fun v => charge s.p F (X, v, I v)
  obtain ⟨cj, bj⟩ := h a b hs.length g cg (fun u hu =>
    tag_bound hB (hs.lower _ hu) (hs.qb _ hu) (hs.ρb _ hu)) X
      (tag_bound hB hx hxb hs.abs_R)
  have m (v) : meter q ρ a b (s.r t * v) = I v :=
    intervalIntegral.integral_congr fun u hu => (unitToll_eq (qp u hu) _ _ _).symm
  let L := s.r t * (√x) ^ (s.p - 3)
  -- Integrand now factors through J; apply the cancellation estimate.
  rw [intervalIntegral.integral_congr (g := fun v => L • s.d (v / t) • J v) ?_]
  · have hr := s.r_pos ht.1
    rw [intervalIntegral.integral_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by unfold L; positivity : 0 ≤ L), mul_assoc _ C]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · exact (mul_le_of_le_one_left (by positivity) (s.r_le ht)).trans
        (Real.rpow_le_rpow (by positivity) (sqroot_le hB hxb) s.p3.le)
    · exact (hest ht.1 J (fun v hv =>
        ⟨cj.contDiffAt, bj v ((abs_le.mpr hv).trans ht.2)⟩)).trans
        (mul_le_mul_of_nonneg_left (s.cost_far ht) hC)
  · intro v hv
    rw [uIcc_of_le (neg_le_self ht.1.le)] at hv
    have he : |s.r t * v| ≤ s.w t := by
      rw [abs_mul, abs_of_pos (s.r_pos ht.1), w, mul_comm t]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hv) (s.r_pos ht.1).le
    dsimp only
    rw [hF _ _ (plus_pos_of_pos xpos _) he (energy_plus_of_pos xpos _), m]
    exact charge_eq xpos ht.1 _ _ _

end Pulse

/-! ## Through integral bound for trials with error in the stress -/

namespace Trial

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  {a b : ℝ}

structure Interval (a b : ℝ) : Prop where
  neg : a < 0
  pos : 0 < b

lemma Interval.le (h : Interval a b) : a ≤ b := (h.neg.trans h.pos).le

structure Regular (a b : ℝ) (f : ℝ → E) : Prop where
  cont : ContinuousOn f (Icc a b)
  cd : ContDiffAt ℝ 6 f 0

variable {D : ℝ} {s : Pulse} {K : ℝ × ℝ → E}

structure Approx (s : Pulse) (K : ℝ × ℝ → E) (a b D t : ℝ) (T : ℝ → E) : Prop where
  cont : ContinuousOn T (Icc a b)
  approx : ∀ x ∈ Icc a b, ‖T x - s.near K t x‖ ≤ D * s.err t ∧ (x ≤ 0 → T x = s.near K t x)

private lemma moment_approx [CompleteSpace E] [CompleteSpace M]
    (h : Interval a b) (hK : ContDiffAt ℝ 6 K (0, 0))
    {W : ℝ → E →L[ℝ] M} (hW : Regular a b W) (hD : 0 ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ T, Approx s K a b D t T →
      ‖∫ x in a..b, W x (T x)‖ ≤ C * s.err t := by
  obtain ⟨J, hJ, hj⟩ := s.weighted_through hK h.neg h.pos hW.cd
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hW.cont
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA a ⟨le_rfl, h.le⟩)
  refine ⟨A * D * |b - a| + J, by positivity, ?_⟩
  filter_upwards [hj, s.continuous_near (hK.of_le (by decide))] with t ej hc
  intro T hT
  have c := hW.cont.clm_apply hT.cont
  have c' := hW.cont.clm_apply hc.continuousOn
  have he : ∀ x ∈ uIoc a b,
      ‖W x (T x) - W x (s.near K t x)‖ ≤ A * (D * s.err t) := by
    rw [uIoc_of_le h.le]
    intro x hx
    replace hx := Ioc_subset_Icc_self hx
    rw [← map_sub]
    exact ((W x).le_opNorm ..).trans (mul_le_mul (hA x hx) (hT.approx x hx).1
      (norm_nonneg _) hA0)
  have g := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [intervalIntegral.integral_sub (c.intervalIntegrable_of_Icc h.le)
    (c'.intervalIntegrable_of_Icc h.le)] at g
  rw [add_mul, mul_right_comm, mul_assoc A]
  exact (norm_le_norm_sub_add ..).trans (add_le_add g ej)

private lemma silent (hd : ∀ e : ℝ, 0 < e → s.d e = 0)
    {t} (ht : 0 < t) {x} (hx : x ≤ 0) : s.near K t x = 0 := by
  unfold Pulse.near
  apply Eq.trans _ (intervalIntegral.integral_zero (a := (0 : ℝ)) (b := s.r t) (μ := volume))
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => ?_)
  rw [uIoc_of_le (s.r_pos ht).le] at hz
  have he : 0 < energy x z :=
    div_pos (sub_pos.mpr (hx.trans_lt (half_pos (sq_pos_of_pos hz.1)))) hz.1
  rw [Pulse.kernel, hd _ (div_pos he (s.w_pos ht)), mul_zero, zero_smul]

end Trial

/-! ## Left moment: triangular integral

Swapping here with the left cut, integrate first in z at fixed e.
A homogeneous leading term of degree j+1 in K leaves (after
changing z to u=z/e) a half-moment of order p+j in e. We only
use a sign test for its coefficient, not its exact value. -/

/-- Positive on the interior after dividing by a power of e,
in the limit of small e at fixed z/e. -/
def Focus (j : ℕ) (K : ℝ × ℝ → ℝ) : Prop :=
  ∃ J : ℝ × ℝ → ℝ,
    (∀ u, ContDiffAt ℝ 0 J (0, u)) ∧
    (∀ u ∈ Ioo (0 : ℝ) 2, 0 < J (0, u)) ∧
    (∀ e u, K (e, e * u) = e ^ (j+1) * J (e, u))

lemma Focus.mul {j : ℕ} {K g : ℝ × ℝ → ℝ} (h : Focus j K)
    (c : ContDiffAt ℝ 0 g (0, 0)) (pos : 0 < g (0, 0)) :
    Focus j (fun v => g v * K v) := by
  obtain ⟨J, hJ, hp, eq⟩ := h
  refine ⟨fun v => g (v.1, v.1 * v.2) * J v, fun u => ?_, ?_, ?_⟩
  · refine (ContDiffAt.comp _ (g := g) ?_ (contDiffAt_fst.prodMk
      (contDiffAt_fst.mul contDiffAt_snd))).mul (hJ u)
    rwa [zero_mul]
  · intro u hu
    dsimp only
    rw [zero_mul]
    exact mul_pos pos (hp u hu)
  · intro e u
    dsimp only
    rw [eq, mul_left_comm]

namespace Pulse

variable (s : Pulse) {a : ℝ} {K : ℝ × ℝ → ℝ}

private lemma trim_ite {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (f : ℝ → ℝ) (P : ℝ → Prop) [DecidablePred P]
    (h : ∀ x ∈ Icc a b, P x ↔ x ∈ Icc c d) :
    (∫ x in a..b, if P x then f x else 0) = ∫ x in c..d, f x := by
  rw [trim hac hcd hdb]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcd]
    exact fun x hx => ite_eq_left ((h x (Icc_subset_Icc hac hdb hx)).mpr hx)
  · intro x hx ne
    exact (h x hx).mp (by_contra fun hn => ne (ite_eq_right hn))

private lemma back_le_zero {z : ℝ} (hz : 0 < z) (e) : back e z ≤ 0 ↔ z ≤ e * 2 := by
  symm
  rw [← mul_le_mul_iff_left₀ hz]
  unfold back
  constructor <;> intro h <;> rarith [h]

private theorem left_triangle (hK : ContDiffAt ℝ 0 K (0, 0)) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] 0,
      (∫ x in a..(0 : ℝ), s.near K t x) =
        ∫ e in (0 : ℝ)..s.w t, ∫ z in (0 : ℝ)..e * 2,
          z ^ (s.p - 2) * s.d (e / s.w t) * K (e, z) := by
  filter_upwards [s.swap hK ha zero_lt_one (· ≤ 0) measurableSet_Iic,
    s.continuous_kernel hK, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)]
    with t swap c ht
  have hr := s.r_pos ht.1
  have hw := s.w_pos ht.1
  have cb : Continuous (fun v : ℝ × ℝ => back v.2 v.1) :=
    ((continuous_fst.pow 2).div_const 2).sub (continuous_snd.mul continuous_fst)
  have cl : Continuous (Function.uncurry (s.label K t)) :=
    continuous_fst.smul (c.comp (cb.prodMk continuous_fst))
  rw [← trim_ite le_rfl ha.le zero_le_one (s.near K t) (· ≤ 0)
      (fun _ hx => ⟨fun h => ⟨hx.1, h⟩, And.right⟩),
    swap, rectangle_swap hr.le (neg_le_self hw.le) cl (fun z e => back e z ≤ 0)
      (cb.measurable measurableSet_Iic)]
  rw [trim (neg_nonpos.mpr hw.le) hw.le le_rfl]
  · refine intervalIntegral.integral_congr fun e he => ?_
    rw [uIcc_of_le hw.le] at he
    have he2 := mul_nonneg he.1 (by norm_num : (0 : ℝ) ≤ 2)
    have hb : 2 * (e * 2) ≤ s.r t := by
      have := he.2
      unfold w at this
      rarith [this, mul_le_mul_of_nonneg_right ht.2 hr.le]
    rw [trim_ite le_rfl he2 (by rarith [he2, hb])]
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => ?_)
      rw [uIoc_of_le he2] at hz
      rw [label_eq, smul_eq_mul, weight, s.mask_one hz.1 (by rarith [hb, hz.2]), mul_one,
        show s.p - 2 = 1 + (s.p - 3) by rarith, Real.rpow_add hz.1, Real.rpow_one]
    · intro z hz
      rcases hz.1.eq_or_lt with h | h
      · simp [← h, back, he2]
      rw [back_le_zero h]
      exact ⟨fun p => ⟨hz.1, p⟩, And.right⟩
  · intro e he hn
    refine ⟨le_of_not_gt fun h => hn ?_, he.2⟩
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := (0 : ℝ)) (b := s.r t) (μ := volume))
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => ?_)
    rw [uIoc_of_le hr.le] at hz
    rw [ite_eq_right (by rw [back_le_zero hz.1]; rarith [hz.1, h])]

private lemma rescale (r b : ℝ) (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..r*b, f x) = ∫ x in (0 : ℝ)..b, r * f (r*x) := by
  symm
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left, mul_zero]

private lemma rescale_one (r : ℝ) (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..r, f x) = ∫ x in (0 : ℝ)..1, r * f (r*x) := by
  simpa only [mul_one] using rescale r 1 f

theorem left_limit (hK : ContDiffAt ℝ 0 K (0, 0)) (ha : a < 0)
    {j : ℕ} (test : Focus j K) :
    ∃ b, 0 < b ∧ Tendsto (fun t => (∫ x in a..(0 : ℝ), s.near K t x) / s.scale j t)
      (𝓝[>] 0) (𝓝 (part (s.p+j) s.d * b)) := by
  obtain ⟨J, cd, pos, eq⟩ := test
  let g (e : ℝ) := ∫ u in (0 : ℝ)..2, u ^ (s.p - 2) * J (e, u)
  have cr := Real.continuous_rpow_const (show 0 ≤ s.p - 2 by rarith [s.hp])
  have cg : ContDiffAt ℝ 0 g 0 := by
    refine ContDiffAt.integral (r₀ := fun v => v.2 ^ (s.p - 2) * J v)
      contDiffAt_const contDiffAt_const (fun u _ => ?_) (by decide)
    exact (contDiff_zero.mpr (cr.comp continuous_snd)).contDiffAt.mul (cd u)
  have p : 0 < g 0 := by
    have c : Continuous (fun u => u ^ (s.p - 2) * J (0, u)) := by
      apply cr.mul
      apply continuous_iff_continuousAt.mpr
      exact fun u => (cd u).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (c.intervalIntegrable ..)
      (fun u hu => mul_pos (Real.rpow_pos_of_pos hu.1 _) (pos u hu)) (by norm_num)
  let G (r : ℝ) := ∫ v in (0 : ℝ)..1, v ^ (s.p + j) * s.d v * g (r * v)
  have q := add_nonneg s.hp0 (Nat.cast_nonneg j)
  have cG : ContDiffAt ℝ 0 G 0 := by
    refine ContDiffAt.integral contDiffAt_const contDiffAt_const (fun v _ =>
      (contDiff_zero.mpr (((Real.continuous_rpow_const q).mul
        s.hd.cd.continuous).comp continuous_snd)).contDiffAt.mul
        (ContDiffAt.comp _ (g := g) ?_ (contDiffAt_fst.mul contDiffAt_snd))) (by decide)
    rwa [zero_mul]
  have G₀ : G 0 = part (s.p+j) s.d * g 0 := by
    simp [G, part, intervalIntegral.integral_mul_const]
  refine ⟨_, p, ?_⟩
  rw [← G₀]
  refine (cG.continuousAt.tendsto.comp s.w_tendsto).congr' ?_
  filter_upwards [s.left_triangle hK ha, self_mem_nhdsWithin] with t ht ht0
  have hw := s.w_pos ht0
  rw [eq_div_iff (s.scale_pos j ht0).ne', mul_comm, Function.comp_apply, ht,
    rescale_one (s.w t)]
  unfold G
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => ?_)
  rw [uIoc_of_le zero_le_one] at hv
  have he := mul_pos hw hv.1
  rw [scale, Real.rpow_add hw, Real.rpow_one, mul_comm _ (s.w t), rescale]
  unfold g
  simp only [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (by norm_num)] at hu
  have h : (s.w t * v) ^ (s.p + j) =
      (s.w t * v) ^ (s.p - 2) * ((s.w t * v) ^ (j + 1) * (s.w t * v)) := by
    rw [show s.p + j = (s.p - 2) + (((j + 1 : ℕ) : ℝ) + 1) by push_cast; rarith,
      Real.rpow_add he, Real.rpow_add he, Real.rpow_natCast, Real.rpow_one]
  rw [eq, mul_div_cancel_left₀ _ hw.ne', Real.mul_rpow he.le hu.1]
  simp only [mul_assoc]
  rw [← mul_assoc (_ ^ _), ← Real.mul_rpow hw.le hv.1.le, h]
  rarith

end Pulse

/-! ## Trial predictions

Through integral bound and left limit give the following.
Form a prediction `u` as the left moment ending exactly at the
horizon (zero in x). Then this prediction, plus the moment from
zero to either endpoint, is very small; here we may replace
the near stress by an approximation which is exact on the left.
And if tested against an appropriate sensor the prediction
is *not* very small. -/

namespace Trial

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Test for a successful response prediction `u`. -/
def Detects (s : Pulse) (R : ℝ × ℝ → M) (u : ℝ → M) : Prop :=
  ∀ (P : M →L[ℝ] ℝ) (j : ℕ), j ≤ 2 → Focus j (fun v => P (R v)) →
    part (s.p+j) s.d ≠ 0 →
    ∀ C, ¬ ∀ᶠ t in 𝓝[>] 0, |P (u t)| ≤ C * s.err t

variable [CompleteSpace E] [CompleteSpace M]
  {a b D : ℝ} (s : Pulse) {K : ℝ × ℝ → E} {W : ℝ → E →L[ℝ] M}

private lemma left (h : Interval a b)
    (hK : ContDiffAt ℝ 6 K (0, 0)) (hW : Regular a b W) :
    Detects s (fun v => W (back v.1 v.2) (K v))
      (fun t => ∫ x in a..(0 : ℝ), W x (s.near K t x)) := by
  intro P j hj test ne C hC
  let G v := P (W (back v.1 v.2) (K v))
  have c : ContDiffAt ℝ 6 G (0, 0) :=
    P.contDiff.comp_contDiffAt _ ((ContDiffAt.comp (g := W) _
      (by simpa [back] using hW.cd) Pulse.cd_back).clm_apply hK)
  obtain ⟨w, wp, lim⟩ := s.left_limit (c.of_le (by decide)) h.neg test
  apply mul_ne_zero ne wp.ne'
  refine tendsto_nhds_unique lim (squeeze_zero_norm' ?_
    (by simpa using (s.decay_ratio hj).const_mul C :
      Tendsto (fun t => C * (s.err t / s.scale j t)) (𝓝[>] 0) (𝓝 0)))
  have cK : ContDiffAt ℝ 0 K (0, 0) := hK.of_le (by decide)
  filter_upwards [self_mem_nhdsWithin, hC, s.continuous_near cK,
    s.near_post cK (fun x => P.comp (W x))] with t ht hc ct eq
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (s.scale_pos j ht), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (s.scale_pos j ht).le
  have i := ((hW.cont.clm_apply ct.continuousOn).mono
    (Icc_subset_Icc le_rfl h.pos.le)).intervalIntegrable_of_Icc h.neg.le (μ := volume)
  rw [intervalIntegral.integral_congr (f := s.near G t) (g := fun x => P (W x (s.near K t x)))
    (fun x _ => (eq x).symm), P.intervalIntegral_comp_comm i]
  exact hc

theorem drill (h : Interval a b)
    (hK : ContDiffAt ℝ 6 K (0, 0)) (hW : Regular a b W) (hD : 0 ≤ D) :
    ∃ u C, 0 ≤ C ∧ Detects s (fun v => W (back v.1 v.2) (K v)) u ∧
      ∀ᶠ t in 𝓝[>] 0,
        ((∀ e, 0 < e → s.d e = 0) → u t = 0) ∧
        ∀ T, Approx s K a b D t T → ∀ v, v = a ∨ v = b →
          ‖u t + ∫ x in (0 : ℝ)..v, W x (T x)‖ ≤ C * s.err t := by
  obtain ⟨C, hC, hc⟩ := moment_approx (s := s) h hK hW hD
  refine ⟨_, C, hC, left s h hK hW, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with t ht ht0
  constructor
  · intro hd
    apply Eq.trans _ (intervalIntegral.integral_zero (a := a) (b := (0 : ℝ)) (μ := volume))
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h.neg.le] at hx
    rw [silent hd ht0 hx.2, map_zero]
  · intro T hT v hv
    rw [intervalIntegral.integral_congr (g := fun x => W x (T x)) ?_]
    · rcases hv with rfl | rfl
      · rw [intervalIntegral.integral_symm, neg_add_cancel, norm_zero]
        exact mul_nonneg hC (s.err_pos ht0).le
      · have c := hW.cont.clm_apply hT.cont
        rw [intervalIntegral.integral_add_adjacent_intervals
          ((c.mono (Icc_subset_Icc le_rfl h.pos.le)).intervalIntegrable_of_Icc h.neg.le)
          ((c.mono (Icc_subset_Icc h.neg.le le_rfl)).intervalIntegrable_of_Icc h.pos.le)]
        exact ht T hT
    · rw [uIcc_of_le h.neg.le]
      intro x hx
      beta_reduce
      rw [(hT.approx x ⟨hx.1, hx.2.trans h.pos.le⟩).2 hx.2]

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer
