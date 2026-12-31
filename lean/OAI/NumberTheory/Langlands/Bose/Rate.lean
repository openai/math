module

public import OAI.NumberTheory.Langlands.Bose.Nu
import all OAI.NumberTheory.Langlands.Bose.Nu
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Bose mixing rate

Monotonicity via Poisson summation. Here the scale s corresponds to variance 1/s².
Cf. Paper VII, Bose projection and digit identities.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Filter Topology Set Real

public theorem mixRate_def (s : ℝ) :
    mixRate s = ∑' k : ℕ, 2 * (k : ℝ)^2 / s^3 * exp (-(k : ℝ)^2 / (2*s^2)) := by unfold mixRate; rfl

namespace Rate

variable {x s : ℝ}

def G (x : ℝ) (n : ℤ) := exp (-x * n^2)
def M (x : ℝ) (n : ℤ) := n^2 * G x n

def θ (x : ℝ) := ∑' n, G x n
def moment (x : ℝ) := ∑' n, M x n


lemma sq_nat (n : ℕ) : (n : ℝ) ≤ (n : ℝ)^2 := by
  cases n
  · simp
  · exact le_self_pow₀ (by norm_cast; omega) (by decide)

lemma summable_G (hx : 0 < x) : Summable (G x) := by
  have h := summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hx) sq_nat
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [G] using h

lemma summable_M (hx : 0 < x) : Summable (M x) := by
  have h : Summable (fun n : ℕ => (n : ℝ)^2 * exp (-x * (n : ℝ)^2)) := by
    refine (summable_pow_mul_exp_neg_nat_mul 2 hx).of_nonneg_of_le
      (fun _ => by positivity) (fun n => mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sq_nat n)
          (neg_nonpos.mpr hx.le))) (sq_nonneg _))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [M, G] using h

lemma deriv_theta (hx : 0 < x) : HasDerivAt θ (-moment x) x := by
  rw [moment, ← tsum_neg]
  have h : x ∈ Ioi (x / 2) := half_lt_self hx
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y => G y n)
    (g' := fun n y => -M y n) (summable_M (half_pos hx)) isOpen_Ioi
    (convex_Ioi _).isPreconnected ?_ ?_ h (summable_G hx) h
  · intro n y _
    convert! ((hasDerivAt_id' y).neg.mul_const ((n : ℝ)^2)).exp using 1
    unfold M G; simp only [Pi.neg_apply]; ring
  · intro n y hy
    unfold M G
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (mem_Ioi.mp hy).le

def a (s : ℝ) := 1 / (2 * s^2)
def b (s : ℝ) := 2 * π^2 * s^2

lemma a_pos (hs : 0 < s) : 0 < a s := by unfold a; positivity
lemma b_pos (hs : 0 < s) : 0 < b s := by unfold b; positivity

lemma poisson (hs : 0 < s) : θ (a s) = √(2 * π) * s * θ (b s) := by
  let t := (2 * π * s^2)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have h₁ : -π * t = -a s := by unfold t a; field_simp
  have h₂ : -π / t = -b s := by unfold t b; rw [div_inv_eq_mul]; ring
  have h₃ : 1 / t ^ ((1:ℝ) / 2) = √(2 * π) * s := by
    rw [← sqrt_eq_rpow, one_div, ← sqrt_inv]
    dsimp only [t]
    rw [inv_inv, sqrt_mul (by positivity), sqrt_sq hs.le]
  simpa only [θ, G, h₁, h₂, h₃] using Real.tsum_exp_neg_mul_int_sq ht

def term (s : ℝ) (k : ℕ) := 2 * (k : ℝ)^2 / s^3 * exp (-(k : ℝ)^2 / (2*s^2))

lemma term_eq (s : ℝ) (k : ℕ) :
    term s k = (M (a s) k + M (a s) (-k)) / s^3 := by
  unfold term M G a
  push_cast; ring_nf

lemma summable_term (hs : 0 < s) : Summable (term s) := by
  obtain ⟨hp, hn⟩ := summable_int_iff_summable_nat_and_neg.mp (summable_M (a_pos hs))
  rw [funext (term_eq s)]
  exact (hp.add hn).div_const _

lemma primal (hs : 0 < s) : mixRate s = moment (a s) / s^3 := by
  change ∑' k, term s k = _
  simp only [term_eq]
  rw [tsum_div_const, tsum_nat_add_neg (summable_M (a_pos hs)),
    show M (a s) 0 = 0 by simp [M], add_zero]
  rfl

def dual (x : ℝ) (n : ℤ) := G x n - 2*x * M x n

lemma summable_dual (hx : 0 < x) : Summable (dual x) :=
  (summable_G hx).sub ((summable_M hx).mul_left _)

lemma duality (hs : 0 < s) :
    mixRate s = √(2 * π) * ∑' n, dual (b s) n := by
  have ha : HasDerivAt a (-1 / s^3) s := by
    convert! (hasDerivAt_const s (1:ℝ)).div (((hasDerivAt_id' s).pow 2).const_mul 2)
      (by dsimp; positivity) using 1
    simp; field_simp
  have hb : HasDerivAt b (4 * π^2 * s) s := by
    convert! ((hasDerivAt_id' s).pow 2).const_mul (2*π^2) using 1
    simp; ring
  have hl := (deriv_theta (a_pos hs)).comp s ha
  have hr := ((hasDerivAt_id' s).const_mul (√(2 * π))).mul
    ((deriv_theta (b_pos hs)).comp s hb)
  have h := hl.unique (hr.congr_of_eventuallyEq
    ((eventually_gt_nhds hs).mono fun _ hx => poisson hx))
  rw [primal hs]
  unfold dual
  rw [(summable_G (b_pos hs)).tsum_sub ((summable_M (b_pos hs)).mul_left _), tsum_mul_left]
  change _ = _ * (θ (b s) - 2 * b s * moment (b s))
  dsimp [Function.comp_apply] at h
  unfold b at *
  linear_combination h

lemma mono_of_deriv {S : Set ℝ} {f : ℝ → ℝ} (hc : Convex ℝ S)
    (h : ∀ x ∈ S, ∃ d, 0 ≤ d ∧ HasDerivAt f d x) : MonotoneOn f S := by
  apply monotoneOn_of_deriv_nonneg hc
  · intro x hx
    obtain ⟨_, _, hd⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, _, hd⟩ := h x (interior_subset hx)
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨_, hd, hf⟩ := h x (interior_subset hx)
    rw [hf.deriv]
    exact hd

lemma term_nonneg (hs : 0 ≤ s) (k) : 0 ≤ term s k := by unfold term; positivity

lemma term_mono (k : ℕ) : MonotoneOn (term · k) (Ioc 0 (1/2)) := by
  obtain rfl | hk := eq_or_ne k 0
  · simpa [term] using (monotoneOn_const : MonotoneOn (fun _ : ℝ => (0 : ℝ)) (Ioc 0 (1/2)))
  refine mono_of_deriv (convex_Ioc ..) fun s ⟨hs, hs'⟩ => ?_
  have h : 0 ≤ (k:ℝ)^2 - 3*s^2 := by
    have : (1:ℝ) ≤ k := by norm_cast; omega
    nlinarith
  refine ⟨term s k * (((k:ℝ)^2 - 3*s^2) / s^3),
    mul_nonneg (term_nonneg hs.le _) (div_nonneg h (by positivity)), ?_⟩
  have d := hasDerivAt_id' s
  convert! ((hasDerivAt_const s (2*(k:ℝ)^2)).div (d.pow 3) (by dsimp; positivity)).mul
    ((hasDerivAt_const s (-(k:ℝ)^2)).div ((d.pow 2).const_mul 2) (by dsimp; positivity)).exp
    using 1
  simp [term]
  field_simp; ring

lemma term_limit (k : ℕ) :
    Tendsto (term · k) (𝓝[>] 0) (𝓝 0) := by
  obtain rfl | hk := eq_or_ne k 0
  · simp [term]
  have h : 0 < (k:ℝ)^2 / 2 := by positivity
  have H := ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact h 3).comp
    (tendsto_inv_nhdsGT_zero.mono_right atTop_le_cocompact)).const_mul (2*(k:ℝ)^2)
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [term, abs_of_pos (mem_Ioi.mp hs)]
  ring_nf

lemma dual_zero (x) : dual x 0 = 1 := by simp [dual, G, M]

lemma dual_mono (n : ℤ) : MonotoneOn (dual · n) (Ici 2) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp only [dual_zero]
    exact monotoneOn_const
  refine mono_of_deriv (convex_Ici _) fun x hx => ?_
  have hn' : 1 ≤ (n:ℝ)^2 := by
    norm_cast
    rcases lt_or_gt_of_ne hn with h|h
    · nlinarith [show n ≤ -1 by omega]
    · nlinarith [show 1 ≤ n by omega]
  refine ⟨(2 * x * (n:ℝ)^2 - 3) * M x n,
    mul_nonneg (by nlinarith [mem_Ici.mp hx]) (by unfold M G; positivity), ?_⟩
  have H := ((hasDerivAt_id' x).neg.mul_const ((n:ℝ)^2)).exp
  convert! H.sub (((hasDerivAt_id' x).const_mul 2).mul (H.const_mul ((n:ℝ)^2))) using 1
  simp [M, G]; ring

lemma dual_limit (n : ℤ) :
    Tendsto (dual · n) atTop (𝓝 (if n = 0 then 1 else 0)) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [dual_zero]
  have h := fun s => tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s ((n:ℝ)^2) (by positivity)
  have H := (h 0).sub ((h 1).const_mul (2*(n:ℝ)^2))
  simp only [rpow_one, rpow_zero, one_mul, mul_zero, sub_zero] at H
  rw [ite_eq_right hn]
  refine H.congr (fun _ => ?_)
  unfold dual M G
  ring_nf

lemma dual_sum_limit :
    Tendsto (fun x => ∑' n, dual x n) atTop (𝓝 1) := by
  have h1 : ∑' n : ℤ, (if n = 0 then 1 else (0:ℝ)) = 1 := by simp
  rw [← h1]
  refine tendsto_tsum_of_dominated_convergence
    (summable_dual (x := 2) (by norm_num)).norm dual_limit ?_
  filter_upwards [eventually_ge_atTop 2] with x hx n
  obtain rfl | hn := eq_or_ne n 0
  · rw [dual_zero, dual_zero]
  have H := dual_limit n
  rw [ite_eq_right hn] at H
  have h : dual x n ≤ 0 := ge_of_tendsto H ((eventually_ge_atTop x).mono
    fun y hy => dual_mono n hx (hx.trans hy) hy)
  rw [norm_of_nonpos h]
  exact (neg_le_neg (dual_mono n self_mem_Ici hx hx)).trans (neg_le_abs _)

lemma mono_left : MonotoneOn mixRate (Ioc 0 (1/2)) := by
  intro x hx y hy h
  exact (summable_term hx.1).tsum_le_tsum (fun k => term_mono k hx hy h) (summable_term hy.1)

lemma mono_right : MonotoneOn mixRate (Ici (1/2)) := by
  intro x hx y hy h
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) (mem_Ici.mp hx)
  have hb : 2 ≤ b x := by
    have hx2 : (1/2 : ℝ)^2 ≤ x^2 := by gcongr; exact hx
    have : (2:ℝ)^2 ≤ π^2 := by gcongr; exact two_le_pi
    unfold b; nlinarith
  have hb' : b x ≤ b y := by unfold b; gcongr
  rw [duality hx', duality (hx'.trans_le h)]
  exact mul_le_mul_of_nonneg_left ((summable_dual (b_pos hx')).tsum_le_tsum
    (fun n => dual_mono n hb (hb.trans hb') hb')
    (summable_dual (b_pos (hx'.trans_le h)))) (sqrt_nonneg _)

end Rate
open Rate

public theorem mixRate_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ mixRate s :=
  tsum_nonneg (term_nonneg hs)

public theorem mixRate_neg (s : ℝ) : mixRate (-s) = -mixRate s := by
  unfold mixRate
  rw [← tsum_neg]
  exact tsum_congr fun k => by simp [pow_succ, div_neg]

public theorem mixRate_zero : mixRate 0 = 0 := by simp [mixRate]

private theorem mono_positive : MonotoneOn mixRate (Ioi 0) := by
  intro x hx y hy h
  rcases le_total (1/2) x with h₁ | h₁
  · exact mono_right h₁ (h₁.trans h) h
  rcases le_total y (1/2) with h₂ | h₂
  · exact mono_left ⟨hx, h₁⟩ ⟨hy, h₂⟩ h
  · exact (mono_left ⟨hx, h₁⟩ ⟨by norm_num, le_rfl⟩ h₁).trans (mono_right self_mem_Ici h₂ h₂)

public theorem mixRate_mono : Monotone mixRate := by
  intro x y h
  if hx : 0 < x then exact mono_positive hx (hx.trans_le h) h
  else if hy : y < 0 then
    rw [← neg_le_neg_iff, ← mixRate_neg, ← mixRate_neg]
    exact mono_positive (neg_pos.mpr hy) (neg_pos.mpr (h.trans_lt hy)) (neg_le_neg h)
  else
    have hx' := mixRate_nonneg (neg_nonneg.mpr (not_lt.mp hx))
    rw [mixRate_neg, neg_nonneg] at hx'
    exact hx'.trans (mixRate_nonneg (not_lt.mp hy))

public theorem mixRate_tendsto_right : Tendsto mixRate (𝓝[>] 0) (𝓝 0) := by
  have H : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ k, ‖term s k‖ ≤ term (1/2) k := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with s hs k
    rw [norm_of_nonneg (term_nonneg hs.1.le _)]
    exact term_mono k hs ⟨by norm_num, le_rfl⟩ hs.2
  have h := tendsto_tsum_of_dominated_convergence (summable_term (by norm_num)) term_limit H
  rw [tsum_zero] at h
  exact h

public theorem mixRate_tendsto : Tendsto mixRate atTop (𝓝 (√(2 * π))) := by
  have hb : Tendsto b atTop atTop :=
    tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) |>.const_mul_atTop (by positivity)
  have h := (dual_sum_limit.comp hb).const_mul (√(2 * π))
  rw [mul_one] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun s hs => (duality hs).symm)

public theorem mixRate_le (s) : mixRate s ≤ √(2 * π) :=
  ge_of_tendsto mixRate_tendsto ((eventually_ge_atTop s).mono fun _ h => mixRate_mono h)

public theorem hasSum_mixRate {s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℕ => 2 * (k : ℝ)^2 / s^3 * exp (-(k : ℝ)^2 / (2*s^2))) (mixRate s) :=
  (summable_term hs).hasSum

end OAI.NumberTheory.Langlands.Bose
