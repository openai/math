module

public import OAI.Analysis.IncompressibleFlow.Cubature.DiffusionStretching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Stopped walk prices for passive propagation

For Papers IV (GV.r) and V (§14). A field evolving by the cubature
scheme with source is estimated at a given terminal target, using
backward walks with transport; these stop on noise excursions,
which have an exponential tail.

* `net` is homogeneous propagation to the target with killing
  on accumulated noise. As a linear operator it prices entry or
  source; this permits **signed** estimates for either.
* `Trial.locality`: an absolute bound checked path by path.
* `Trial.stopped`: approximate evolution. Charge each step
  defect by the net price *on its own remaining walk*. The price
  of lateral traces comes with the tail probability bound.

This is discrete; we estimate the resulting finite expectations
by elementary means including a cosh barrier.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.Analysis.IncompressibleFlow.Cubature

open Set
open scoped VectorCalculus.FastVector BigOperators

local notation "Field" => R3 → R3
local notation "End3" => R3 →L[ℝ] R3

/-! ## Barrier -/

/-- Stop tail; exponential in q² / (viscosity × duration)
after optimizing the tilt r ≥ 0. -/
@[expose] public def tail (ν q r t : ℝ) : ℝ :=
  6 * Real.exp (3 * r ^ 2 * ν * t - r * q / 2)

-- Sum of six exponentials. Time t is duration remaining on the backward walk.
private def bar (ν q r t : ℝ) (z : R3) : ℝ :=
  Real.exp (3 * r ^ 2 * ν * t - r * q / 2) *
    ∑ i, (2 * Real.cosh (r * z i))

variable {ν q r t h : ℝ}

private theorem bar_nonneg (z : R3) : 0 ≤ bar ν q r t z := by
  unfold bar
  positivity

private theorem bar_zero : bar ν q r t 0 = tail ν q r t := by
  simp [bar, tail]
  ring

private theorem large_coord (z : R3) (hq : 0 < q) (hz : q ≤ ‖z‖) :
    ∃ i, q / 2 ≤ |z i| := by
  by_contra! h
  have : q ^ 2 ≤ 3 * (q / 2) ^ 2 := calc
    _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hq.le hz _
    _ = ∑ i, |z i| ^ 2 := EuclideanSpace.norm_sq_eq z
    _ ≤ ∑ _i : Fin 3, (q / 2) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i).le _
    _ = _ := by simp
  linarith [show 0 < q ^ 2 from by positivity]

private theorem bar_big (hv : 0 ≤ ν) (hr : 0 ≤ r) (ht : 0 ≤ t) (hq : 0 < q)
    {z : R3} (hz : q ≤ ‖z‖) : 1 ≤ bar ν q r t z := by
  obtain ⟨i, hi⟩ := large_coord z hq hz
  unfold bar
  have he : Real.exp (r * q / 2) ≤ 2 * Real.cosh (r * z i) := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have hex : Real.exp (r * q / 2) ≤ Real.exp |r * z i| := by
      rw [Real.exp_le_exp, abs_mul, abs_of_nonneg hr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hi hr
    linarith [Real.exp_pos (-|r * z i|)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (he.trans (Finset.single_le_sum (f := fun j => 2 * Real.cosh (r * z j))
      (fun _ _ => by positivity) (Finset.mem_univ i))) (Real.exp_pos _).le)
  rw [← Real.exp_add, sub_add_cancel]
  exact Real.one_le_exp (by positivity)

private theorem cosh_noise (hv : 0 ≤ ν) (hh : 0 ≤ h) (i : Fin 3) (d : Dir) :
    Real.cosh (r * noise ν h d i) ≤ Real.exp (3 * r ^ 2 * ν * h) := by
  apply (Real.cosh_le_exp_half_sq _).trans
  rw [Real.exp_le_exp, mul_pow]
  have : noise ν h d i ^ 2 ≤ 6 * ν * h := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (noise ν h d) i) 2).trans ?_
    rw [norm_noise, Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left this (sq_nonneg r)]

private theorem cosh_pair (x y C : ℝ) (hC : Real.cosh y ≤ C) :
    2 * Real.cosh (x + y) + 2 * Real.cosh (x - y) ≤
      C * (2 * Real.cosh x) + C * (2 * Real.cosh x) := by
  rw [Real.cosh_add, Real.cosh_sub]
  linarith only [mul_le_mul_of_nonneg_left hC (Real.cosh_pos x).le]

private theorem bar_avg (hv : 0 ≤ ν) (hh : 0 ≤ h) (z : R3) :
    (𝔼 d, bar ν q r t (z + noise ν h d)) ≤ bar ν q r (t + h) z := by
  unfold bar
  rw [← Finset.mul_expect, show 3 * r ^ 2 * ν * (t + h) - r * q / 2 =
    (3 * r ^ 2 * ν * t - r * q / 2) + (3 * r ^ 2 * ν * h) by ring, Real.exp_add, mul_assoc (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply avg_pairs_le
  intro j
  rw [noise_false]
  change 2 * Real.cosh (r * (z i + _)) + 2 * Real.cosh (r * (z i - _)) ≤ _
  rw [mul_add, mul_sub]
  exact cosh_pair _ _ _ (cosh_noise hv hh i (j, true))

/-! ## Walks -/

/-- Position, accumulated noise, accumulated matrix for a walk in progress. -/
public structure Visit where
  x : R3
  z : R3
  M : End3

variable {dt : ℕ → ℝ} {u : ℕ → Field} {i k a b : ℕ} {s : Visit} {x : R3}

section
variable (ν q dt u)

/-- Backward step choice. -/
@[expose] public def Visit.prev (i : ℕ) (s : Visit) (d : Dir) : Visit where
  x := back ν (dt i) (u i) s.x d
  z := s.z + noise ν (dt i) d
  M := s.M * amp (dt i) (u i) s.x

/-- Conditions of a stopped trial. The predicate for reachable states can be
any upper bound: until stopping it allows taking any of the six steps. -/
public structure Trial (b : ℕ) (x : R3) (reach : ℕ → Visit → Prop) : Prop where
  visc : 0 ≤ ν
  stop : 0 < q
  time {i : ℕ} : i < b → 0 ≤ dt i
  start : reach b ⟨x, 0, 1⟩
  walk {i : ℕ} {s : Visit} : i < b → reach (i + 1) s → ‖s.z‖ < q → ∀ d, reach i (s.prev ν dt u i d)

private def Visit.eval (s : Visit) : (Field) →ₗ[ℝ] R3 :=
  s.M.toLinearMap.comp (LinearMap.proj s.x)

private def pull (a : ℕ) : ℕ → Visit → (Field) →ₗ[ℝ] R3
  | 0, s => if ‖s.z‖ < q then s.eval else 0
  | i+1, s =>
    if ‖s.z‖ < q then
      if a ≤ i then 𝔼 d, pull a i (s.prev ν dt u i d) else s.eval
    else 0

/-- Linear operator from knot `a` to the target at `b`, with killing. -/
public def net (b : ℕ) (x : R3) (a : ℕ) : (Field) →ₗ[ℝ] R3 :=
  pull ν q dt u a b ⟨x, 0, 1⟩

end

local notation "P" => pull ν q dt u

private theorem pull_dead (hz : q ≤ ‖s.z‖) : P a k s = 0 := by
  cases k <;> rw [pull, ite_eq_right hz.not_gt]

private theorem pull_start (hz : ‖s.z‖ < q) (g : Field) :
    P a a s g = s.M (g s.x) := by
  cases a with
  | zero => rw [pull, ite_eq_left hz]; rfl
  | succ i => rw [pull, ite_eq_left hz, ite_eq_right (Nat.not_succ_le_self i)]; rfl

private theorem pull_step (hz : ‖s.z‖ < q) (lt : a ≤ i) (g : Field) :
    P a (i + 1) s g = 𝔼 d, P a i (s.prev ν dt u i d) g := by
  rw [pull, ite_eq_left hz, ite_eq_left lt, Finset.expect, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

variable {reach : ℕ → Visit → Prop}
local notation "L" => net ν q dt u b x

/-- Price input or defect by a pathwise bound including matrix gain. -/
public theorem Trial.locality (w : Trial ν q dt u b x reach) (le : a ≤ b)
    {g : Field} {C : ℝ} (hC : 0 ≤ C) (h : ∀ ⦃s⦄, reach a s → ‖s.M (g s.x)‖ ≤ C) :
    ‖L a g‖ ≤ C := by
  suffices ∀ i, a ≤ i → i ≤ b → ∀ s, reach i s → ‖P a i s g‖ ≤ C from
    this b le le_rfl _ w.start
  intro i hai
  induction i, hai using Nat.le_induction with
  | base =>
    intro _ s hs
    rcases lt_or_ge ‖s.z‖ q with hz | hz
    · rw [pull_start hz]
      exact h hs
    · simpa [pull_dead hz] using hC
  | succ i hi ih =>
    intro hb s hs
    rcases lt_or_ge ‖s.z‖ q with hz | hz
    · rw [pull_step hz hi]
      exact (norm_avg_le _).trans (Finset.expect_le Finset.univ_nonempty fun d _ =>
        ih (Nat.le_of_lt hb) _ (w.walk hb hs hz d))
    · simpa [pull_dead hz] using hC

/-! ## Defect pricing -/

-- The lateral remainder, after subtracting predictions from input and step defects.
private def rem (ν q : ℝ) (dt : ℕ → ℝ) (u f : ℕ → Field) (a k : ℕ) (s : Visit) : R3 :=
  s.M (f k s.x) - pull ν q dt u a k s (f a) -
    ∑ j ∈ Finset.Ico a k, pull ν q dt u (j + 1) k s
      (f (j + 1) - step ν (dt j) (u j) (f j))

variable {f : ℕ → Field}
local notation "R" => rem ν q dt u f a

-- Fresh: all terms average except for the last defect,
-- which puts us back on the step stencil.
private theorem rem_step (hz : ‖s.z‖ < q) (hi : a ≤ i) :
    R (i + 1) s = 𝔼 d, R i (s.prev ν dt u i d) := by
  have stencil :
      s.M (step ν (dt i) (u i) (f i) s.x) =
      𝔼 d, (s.prev ν dt u i d).M (f i (s.prev ν dt u i d).x) :=
    map_avg (s.M * amp (dt i) (u i) s.x) _
  unfold rem
  rw [Finset.sum_Ico_succ_top hi, pull_start hz, Pi.sub_apply, map_sub,
    sub_add_eq_sub_sub, sub_right_comm, sub_right_comm (s.M _) _ (_ - _),
    sub_sub_cancel, stencil,
    Finset.expect_sub_distrib, Finset.expect_sub_distrib, pull_step hz hi, Finset.expect_sum_comm]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun j hj => pull_step hz (Finset.mem_Ico.mp hj).2 _)

private theorem rem_bound (w : Trial ν q dt u b x reach) (tilt : 0 ≤ r)
    {lat : ℝ} (hl : 0 ≤ lat)
    (exit : ∀ ⦃i⦄, i ∈ Ico a b → ∀ ⦃s⦄, reach i s → q ≤ ‖s.z‖ → ‖s.M (f i s.x)‖ ≤ lat)
    (ha : a ≤ k) (hb : k ≤ b) (hs : reach k s) (hz : ‖s.z‖ < q) :
    ‖R k s‖ ≤ lat * bar ν q r (∑ j ∈ Finset.Ico a k, dt j) s.z := by
  induction k, ha using Nat.le_induction generalizing s with
  | base =>
    rw [rem, pull_start hz, Finset.Ico_self, Finset.sum_empty, sub_self, sub_zero, norm_zero]
    exact mul_nonneg hl (bar_nonneg _)
  | succ i hi ih =>
    rw [rem_step hz hi, Finset.sum_Ico_succ_top hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left (bar_avg w.visc (w.time hb) _) hl)
    rw [Finset.mul_expect]
    refine (norm_avg_le _).trans (Finset.expect_le_expect fun d _ => ?_)
    have h := w.walk hb hs hz d
    rcases lt_or_ge ‖(s.prev ν dt u i d).z‖ q with fresh | dead
    · exact ih (Nat.le_of_lt hb) h fresh
    · have ht : 0 ≤ ∑ j ∈ Finset.Ico a i, dt j :=
        Finset.sum_nonneg fun _ hj => w.time ((Finset.mem_Ico.mp hj).2.trans hb)
      simp only [rem, pull_dead dead, LinearMap.zero_apply, Finset.sum_const_zero, sub_zero]
      exact (exit ⟨hi, hb⟩ h dead).trans
        (le_mul_of_one_le_right hl (bar_big w.visc tilt ht w.stop dead))

/-- Stopped passive estimate, for approximate cubature propagation
from knot `a` to the target. Charge traces at exits, and defects at their
net prices (here with one rate). -/
public theorem Trial.stopped (w : Trial ν q dt u b x reach) (le : a ≤ b) (tilt : 0 ≤ r)
    {lat fee : ℝ} (hl : 0 ≤ lat)
    (exit : ∀ ⦃i⦄, i ∈ Ico a b → ∀ ⦃s⦄, reach i s → q ≤ ‖s.z‖ → ‖s.M (f i s.x)‖ ≤ lat)
    (rate : ∀ ⦃i⦄, i ∈ Ico a b →
      ‖L (i + 1) (f (i + 1) - step ν (dt i) (u i) (f i))‖ ≤ dt i * fee) :
    let T := ∑ i ∈ Finset.Ico a b, dt i
    ‖f b x - L a (f a)‖ ≤ T * fee + lat * tail ν q r T := by
  have h := rem_bound w tilt hl exit le le_rfl w.start (norm_zero.trans_lt w.stop)
  rw [rem, bar_zero] at h
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add
    ((norm_sum_le_of_le _ fun i hi => rate (Finset.mem_Ico.mp hi)).trans_eq
      (Finset.sum_mul ..).symm) h)

end OAI.Analysis.IncompressibleFlow.Cubature
