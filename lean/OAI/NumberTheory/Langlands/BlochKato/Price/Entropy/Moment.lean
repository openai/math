module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Season
public import OAI.NumberTheory.Langlands.BlochKato.Price.Action
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moments

Formulation. `Roots`: infimum/supremum and convergence, quantitative
enclosure. Applied with limit the right trim (left for column version).

MS: price:trims:moment and price:trims:compute.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment

open scoped Ac
open Set MeasureTheory Filter Topology

variable {C : Ac.{0}} [Tensor C] {X Y Z W : C}

/-- Right trim of length `p⁻¹`. -/
def R (r : Rank C) (p : ℝ) := r.trim (1 - p⁻¹) 1

/-- Left trim of length `p⁻¹`. -/
def L (r : Rank C) (p : ℝ) := r.trim 0 p⁻¹

/-- Tensor powers (ending in unit). -/
def powObj (X : C) : ℕ → C
  | 0 => tUnit C
  | n + 1 => X ⊗ₒ powObj X n

/-- Arrow tensor power with matching parenthesization. -/
def powArr (f : Mor X Y) : (n : ℕ) → Mor (powObj X n) (powObj Y n)
  | 0 => aid (tUnit C)
  | n + 1 => f ⊗ₐ powArr f n

/-- Row singular moment. -/
def M (r : Rank C) (p : ℝ) (f : Mor X Y) :=
  ∫ x : unitInterval, (x : ℝ) ^ p ∂(law r f)

/-- Row tail supremum. -/
def m (r : Rank C) (p : ℝ) (f : Mor X Y) :=
  sSup ((fun a : ℝ => a ^ (p - 1) * tail r f a) '' Ioc 0 1)

def rt (n : ℕ) (x : ℝ) := x ^ ((n : ℝ)⁻¹)

def error (n : ℕ) : ℝ := rt n (1 + 2 * n / Real.exp 1) - 1

/-- Root formulas, including the enclosure and rate. -/
structure Roots (p A z : ℝ) (U ℓ : ℕ → ℝ) : Prop where
  lim_high : Tendsto (fun n => rt n (U n)) atTop (𝓝 z)
  lim_low : Tendsto (fun n => rt n (ℓ n)) atTop (𝓝 z)
  infimum : IsGLB ((fun n => rt n (U n)) '' Ioi 0) z
  supremum : IsLUB ((fun n => rt n (ℓ n)) '' Ioi 0) z
  bracket n (hn : 0 < n) : z ∈ Icc (rt n (p * ℓ n)) (rt n (U n))
  rate n (hn : 0 < n) : rt n (U n) - rt n (p * ℓ n) ≤ A * error n

def RowRoots (r : Rank C) (p : ℝ) (f : Mor X Y) : Prop :=
  Roots p (r.val f) ((R r p).val f)
    (fun n => M r p (powArr f n))
    (fun n => m r p (powArr f n))

lemma right_cut {p : ℝ} (hp : 1 ≤ p) : Trim.Cut (1 - p⁻¹) 1 := by
  have pp : 0 < p := zero_lt_one.trans_le hp
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hp), sub_lt_self _ (by positivity), le_rfl⟩

lemma cost_pow (r : Rank C) (f : Mor X Y) (n : ℕ) :
    (r.val (powArr f n) : ℝ) = (r.val f : ℝ) ^ n := by
  induction n with
  | zero =>
    change (r.val (aid (tUnit C)) : ℝ) = _
    rw [pow_zero]; exact_mod_cast r.unit
  | succ n ih =>
    change (r.val (f ⊗ₐ powArr f n) : ℝ) = _
    rw [r.mul, NNReal.coe_mul, ih, pow_succ']

variable {n : ℕ} {x y : ℝ}

lemma rt_le (hx : 0 ≤ x) (hxy : x ≤ y) : rt n x ≤ rt n y :=
  Real.rpow_le_rpow hx hxy (by positivity)

lemma rt_pow (hx : 0 ≤ x) (hn : 0 < n) : rt n (x ^ n) = x :=
  Real.pow_rpow_inv_natCast hx hn.ne'

lemma rt_mul (hx : 0 ≤ x) (hy : 0 ≤ y) : rt n (x * y) = rt n x * rt n y :=
  Real.mul_rpow hx hy

lemma error_nn : 0 ≤ error n :=
  sub_nonneg.mpr (Real.one_le_rpow (by simp only [le_add_iff_nonneg_right]; positivity)
    (by positivity))

lemma factor_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => rt n (1 + c * n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + c * n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  apply ((tendsto_rpow_div_mul_add c 1 (-1) zero_ne_one).comp h).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, rt]
  congr 1
  field_simp
  ring

lemma error_zero : Tendsto error atTop (𝓝 0) := by
  have e := (factor_one (show 0 < 2 / Real.exp 1 by positivity)).sub_const 1
  rw [sub_self] at e
  simpa only [div_mul_eq_mul_div] using! e

lemma tendsto_rt (hx : 0 < x) : Tendsto (fun n => rt n x) atTop (𝓝 1) := by
  rw [← Real.rpow_zero x]
  exact tendsto_const_nhds.rpow tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    (.inl hx.ne')

lemma squeeze {p A z : ℝ} {U ℓ : ℕ → ℝ} (pp : 0 < p)
    (nn : ∀ n, 0 ≤ ℓ n)
    (low : ∀ n, 0 < n → rt n (ℓ n) ≤ z)
    (high : ∀ n, 0 < n → z ≤ rt n (U n))
    (gap : ∀ n, 0 < n → rt n (U n) - rt n (p * ℓ n) ≤ A * error n) :
    Tendsto (fun n => rt n (U n)) atTop (𝓝 z) ∧
      Tendsto (fun n => rt n (ℓ n)) atTop (𝓝 z) := by
  have ze : Tendsto (fun n => A * error n) atTop (𝓝 0) :=
    mul_zero A ▸ error_zero.const_mul A
  have ub := (tendsto_rt pp).mul_const z
  have lb := ze.const_sub z
  rw [one_mul] at ub
  rw [sub_zero] at lb
  have lo : Tendsto (fun n => rt n (p * ℓ n)) atTop (𝓝 z) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lb ub ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      linarith only [gap n hn, high n hn]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [rt_mul pp.le (nn _)]
      exact mul_le_mul_of_nonneg_left (low n hn) (Real.rpow_nonneg pp.le _)
  constructor
  · have h := lo.add ze
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · exact (eventually_gt_atTop 0).mono fun n hn => high n hn
    · filter_upwards [eventually_gt_atTop 0] with n hn
      linarith only [gap n hn]
  · have l := (tendsto_rt (inv_pos.mpr pp)).mul lo
    rw [one_mul] at l
    apply l.congr'
    filter_upwards with n
    rw [← rt_mul (by positivity) (mul_nonneg pp.le (nn _)), inv_mul_cancel_left₀ pp.ne']

lemma roots_of_gap {p A z : ℝ} {U ℓ : ℕ → ℝ} (hp : 1 ≤ p)
    (nn : ∀ n, 0 ≤ ℓ n)
    (br : ∀ n, 0 < n → z ∈ Icc (rt n (p * ℓ n)) (rt n (U n)))
    (gap : ∀ n, 0 < n → rt n (U n) - rt n (p * ℓ n) ≤ A * error n) :
    Roots p A z U ℓ := by
  have pp : 0 < p := zero_lt_one.trans_le hp
  have low n (hn : 0 < n) := le_trans (rt_le (nn n) (le_mul_of_one_le_left (nn n) hp)) (br n hn).1
  obtain ⟨hi, lo'⟩ := squeeze pp nn low (fun n hn => (br n hn).2) gap
  refine ⟨hi, lo', ⟨?_, ?_⟩, ⟨?_, ?_⟩, br, gap⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact (br n hn).2
  · exact fun x hx => ge_of_tendsto hi
      ((eventually_gt_atTop 0).mono fun n hn => hx ⟨n, hn, rfl⟩)
  · rintro _ ⟨n, hn, rfl⟩
    exact low n hn
  · exact fun x hx => le_of_tendsto lo'
      ((eventually_gt_atTop 0).mono fun n hn => hx ⟨n, hn, rfl⟩)

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment
