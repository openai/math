module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Geo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi.ExponentialBid
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Charging a geometric law below the exponential law
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Meters Tensor.Penalty.Amplify _root_.MeasureTheory

private lemma split {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hf : IntegrableOn f (Set.Ioi a)) :
    ∫ x in Set.Ioc a b, f x =
      (∫ x in Set.Ioi a, f x) - ∫ x in Set.Ioi b, f x := by
  rw [eq_sub_iff_add_eq,
    ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi h)),
    Set.Ioc_union_Ioi_eq_Ioi h]

private lemma couple {d : ℝ} (hd : 0 ≤ d) {f : ℝ → ℝ} {g : ℕ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (pos : ∀ x, 0 < x → 0 ≤ f x) (g0 : g 0 ≤ 0)
    (cmp : ∀ (j : ℕ) (x : ℝ), 0 < x → j ≤ (d + 1) * x → Real.exp (-x) * g j ≤ f x)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, geoWeight d j * g j ≤ ∫ x in Set.Ioi 0, f x := by
  rcases hd.eq_or_lt' with rfl | hd
  · refine le_trans (Finset.sum_nonpos ?_) (setIntegral_nonneg measurableSet_Ioi pos)
    rintro (_|j) _ <;> simp [geoWeight,g0]
  have dd : 0 < d + 1 := by positivity
  let s := -Real.log (d / (d + 1))
  have hq := div_pos hd dd
  have hs : (d + 1)⁻¹ ≤ s := by
    rw [show (d + 1)⁻¹ = -(d / (d + 1) - 1) by field_simp; ring]
    exact neg_le_neg (Real.log_le_sub_one_of_pos hq)
  have s0 := (inv_pos.mpr dd).le.trans hs
  let a (j : ℕ) := j * s
  let F j := ∫ x in Set.Ioi (a j), f x
  have pa j : 0 ≤ a j := mul_nonneg (Nat.cast_nonneg _) s0
  calc
    _ ≤ ∑ j ∈ Finset.range n, (F j - F (j+1)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have ha : a j ≤ a (j+1) := mul_le_mul_of_nonneg_right (by simp) s0
      have tg : geoWeight d j = ∫ x in Set.Ioc (a j) (a (j+1)), Real.exp (-x) := by
        have ta j : Real.exp (-a j) = (d / (d+1)) ^ j := by
          simp [a,s,Real.exp_nat_mul,Real.exp_log hq]
        rw [split ha (integrableOn_exp_neg_Ioi _), integral_exp_neg_Ioi,
          integral_exp_neg_Ioi,ta,ta,pow_succ,geoWeight]
        field_simp
        ring
      have int := hf.mono_set (Set.Ioi_subset_Ioi (pa j))
      unfold F
      rw [tg, ← integral_mul_const, ← split ha int]
      refine setIntegral_mono_on
        (((integrableOn_exp_neg_Ioi _).mono_set Set.Ioc_subset_Ioi_self).integrable.mul_const _)
        (int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc (fun x hx =>
          cmp j x ((pa j).trans_lt hx.1) ?_)
      rw [← div_le_iff₀' dd, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans hx.1.le
    _ ≤ _ := by
      have : 0 ≤ F n := setIntegral_nonneg measurableSet_Ioi fun x hx =>
        pos x ((pa n).trans_lt hx)
      rw [Finset.sum_range_sub']
      refine (sub_le_self _ this).trans ?_
      simp [F,a]

namespace Plan
variable {I J W L : Type} {K : GField}
variable (p : Plan I J W L K)

lemma rate_nonneg (k i) : 0 ≤ p.rate k i := by
  unfold rate; positivity

lemma curve_nonneg (σ i x) : 0 ≤ p.curve σ i x := Psi.env_nonneg ..

variable [Fintype I] [Fintype J]

namespace Valid
variable {p} (hp : p.Valid)
include hp

private lemma curve_le (σ i) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h : ∀ l, 0 ≤ p.o.Y i σ l → x * p.o.Y i σ l - p.o.A i * p.o.b i σ l ≤ z) :
    p.curve σ i x ≤ z := by
  rcases isEmpty_or_nonempty L with e|e
  · simpa [curve,Psi.env,iSup,Set.range_eq_empty] using hz
  refine Psi.env_le hz fun l => ?_
  rcases le_total (p.o.Y i σ l) 0 with hy | hy
  · exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hx hy).trans
      (mul_nonneg (hp.toReady.A_nonneg i) (hp.quoteOK.b_nonneg ..)))).trans hz
  exact h l hy

lemma curve_bound (σ i x) (hx : 0 ≤ x) : p.curve σ i x ≤ x * p.H :=
  hp.curve_le σ i hx (mul_nonneg hx hp.H_nonneg) fun _ _ =>
    (sub_le_self _ (mul_nonneg (hp.toReady.A_nonneg i)
      (hp.quoteOK.b_nonneg ..))).trans (mul_le_mul_of_nonneg_left (hp.excess ..) hx)

lemma penalty_nonneg (k i j) : 0 ≤ p.penalty k i j :=
  mul_nonneg hp.δ_pos.le (favg_nonneg fun _ => p.curve_nonneg ..)

lemma penalty_bound (k i j) :
    p.penalty k i j ≤ p.δ * (p.rate k i * j * p.H) :=
  mul_le_mul_of_nonneg_left (favg_le (fun σ => hp.curve_bound σ _ _
    (mul_nonneg (p.rate_nonneg ..) (by positivity)))) hp.δ_pos.le

lemma penalty_zero (k i) : p.penalty k i 0 = 0 :=
  le_antisymm (by simpa using hp.penalty_bound k i 0) (hp.penalty_nonneg ..)

lemma penalty_slow (k i) : Slow (p.penalty k i) := by
  refine ⟨p.δ * (p.rate k i * p.H), fun j => ?_⟩
  rw [abs_of_nonneg (hp.penalty_nonneg ..)]
  refine (hp.penalty_bound ..).trans ?_
  linarith [mul_nonneg hp.δ_pos.le (mul_nonneg (p.rate_nonneg k i) hp.H_nonneg)]

variable [Finite L]

lemma curve_mono (σ i) {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z) :
    p.curve σ i x ≤ p.curve σ i z :=
  hp.curve_le σ i hx (p.curve_nonneg ..) fun l hy =>
    (tsub_le_tsub_right (mul_le_mul_of_nonneg_right hz hy) _).trans
      (Psi.le_env _ (fun l => p.o.A i * p.o.b i σ l) z l)

lemma penalty_mono (k i) : Monotone (p.penalty k i) := by
  intro j j' hj
  refine mul_le_mul_of_nonneg_left (favg_mono (fun σ => hp.curve_mono σ i ?_ ?_)) hp.δ_pos.le
  · exact mul_nonneg (p.rate_nonneg ..) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (p.rate_nonneg ..)

private lemma curve_est (σ i) {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x)
    (h : z ≤ (p.o.A i + 2 * p.κ) * x) :
    p.curve σ i z ≤ p.o.A i * Psi.env (p.o.Y i σ) (p.o.b i σ) x + p.e * x := by
  have a := hp.toReady.A_nonneg i
  refine hp.curve_le _ _ hz (add_nonneg (mul_nonneg a (Psi.env_nonneg ..))
    (mul_nonneg hp.e_pos.le hx)) (fun l hy => ?_)
  have : (2 * p.κ) * p.o.Y i σ l ≤ p.e := le_trans
    (mul_le_mul_of_nonneg_left (hp.excess ..) (by have := hp.κ_pos; positivity)) hp.buffer
  linarith [mul_le_mul_of_nonneg_left (Psi.le_env (p.o.Y i σ) (p.o.b i σ) x l) a,
    mul_le_mul_of_nonneg_right h hy, mul_le_mul_of_nonneg_right this hx]

private lemma curve_couple (σ i k) {d : ℝ} (hd : 0 ≤ d)
    (h : p.rate k i * (d+1) ≤ p.o.A i + 2 * p.κ)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, geoWeight d j * p.curve σ i (p.rate k i * j) ≤
      p.o.A i * Psi.charge (p.o.Y i σ) (p.o.b i σ) + p.e := by
  let := Fintype.ofFinite L
  have hi : IntegrableOn (fun x => Real.exp (-x) * Psi.env (p.o.Y i σ) (p.o.b i σ) x)
      (Set.Ioi 0) := by
    rcases isEmpty_or_nonempty L with e|e
    · simp [Psi.env,iSup,Set.range_eq_empty]
    exact Psi.integrable_charge_kernel _ (hp.quoteOK.b_nonneg i σ)
  have h1 := hi.integrable.const_mul (p.o.A i)
  have h2 := Psi.integrable_exp_first.integrable.const_mul p.e
  suffices ∑ j ∈ Finset.range n, geoWeight d j * p.curve σ i (p.rate k i * j) ≤
      ∫ x in Set.Ioi 0, p.o.A i * (Real.exp (-x) * Psi.env (p.o.Y i σ) (p.o.b i σ) x)
        + p.e * (Real.exp (-x) * x) by
    rwa [integral_add h1 h2, integral_const_mul, integral_const_mul, Psi.integral_exp_first,
      mul_one] at this
  refine couple hd (h1.add h2) ?_ ?_ ?_ n
  · intro x hx
    exact add_nonneg (mul_nonneg (hp.toReady.A_nonneg i)
      (mul_nonneg (Real.exp_pos _).le (Psi.env_nonneg ..)))
      (mul_nonneg hp.e_pos.le (by positivity))
  · simpa using hp.curve_bound σ i 0 le_rfl
  intro j x hx hj
  refine (mul_le_mul_of_nonneg_left (hp.curve_est σ i ?_ hx.le ?_) (Real.exp_pos _).le).trans_eq ?_
  · exact mul_nonneg (p.rate_nonneg ..) (Nat.cast_nonneg _)
  · exact (mul_le_mul_of_nonneg_left hj (p.rate_nonneg ..)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h hx.le)
  · simp only [Pi.add_apply]; ring

lemma geo_penalty_le (i k) {d : ℝ} (hd : 0 ≤ d)
    (h : p.rate k i * (d+1) ≤ p.o.A i + 2 * p.κ) :
    geo d (p.penalty k i) ≤ p.charge i := by
  let := Fintype.ofFinite (K →+* ℂ)
  refine ((hp.penalty_slow ..).summable hd).tsum_le_of_sum_range_le ?_
  intro n
  have v := mul_le_mul_of_nonneg_left (favg_mono fun σ => hp.curve_couple σ i k hd h n)
    hp.δ_pos.le
  rw [favg_add, favg_mul, favg_const] at v
  refine le_of_eq_of_le ?_ v
  simp only [penalty, favg_eq]
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  ring

end Valid
end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
