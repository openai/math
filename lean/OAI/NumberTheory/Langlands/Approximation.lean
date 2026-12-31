module

public import OAI.NumberTheory.Langlands.IsWeilTest.WeilTestDefs
public import OAI.NumberTheory.Langlands.ExplicitData.AnalyticDefs
public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
public import OAI.NumberTheory.Langlands.UnitDefs
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.Analysis.Langlands.LaplaceConvolution
import OAI.Analysis.Langlands.LaplaceVerticalStrips
import OAI.Analysis.Langlands.LaplaceInterpolation
import OAI.NumberTheory.Langlands.HalfInversion
import OAI.NumberTheory.Langlands.IsWeilTest.InvertsWeil
import OAI.NumberTheory.Langlands.WeilTest
import OAI.NumberTheory.Langlands.ExplicitBasic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Extending a trace identity to Weil tests
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Complex Set
open scoped ContDiff Real Topology ComplexConjugate

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

/-- Approximation with a Laplace transform bound relative to that of the limit.
Convenient to pass identities from smooth compact tests to wider tests. -/
structure LaplaceApprox (u : ℕ → ℝ → ℂ) (f : ℝ → ℂ) : Prop where
  tendsto (z : ℂ) : Tendsto (fun n ↦ laplace (u n) z) atTop (𝓝 (laplace f z))
  bound (σ : ℝ) : ∃ C : ℝ, ∀ n (z : ℂ), z.re = σ →
    ‖laplace (u n) z‖ ≤ ‖laplace f z‖ * C

lemma exists_laplaceApprox {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ u, (∀ n, ContDiff ℝ ∞ (u n)) ∧ (∀ n, HasCompactSupport (u n)) ∧
      LaplaceApprox u f := by
  obtain ⟨g, hg, hgc, -, hg1⟩ := exists_laplace_eq isOpen_univ univ_nonempty 0 1
  let a : ℕ → ℝ := fun n ↦ n+1
  have ha (n) : 1 ≤ a n := by simp [a]
  have hp (n) : 0 < a n := zero_lt_one.trans_le (ha n)
  let u (n) (x : ℝ) := a n * g (a n * x)
  have hu (n) : ContDiff ℝ ∞ (u n) := by unfold u; fun_prop
  have huc (n) : HasCompactSupport (u n) :=
    (hgc.comp_homeomorph (Homeomorph.mulLeft₀ _ (hp n).ne')).comp_left
      (g := fun x : ℂ ↦ a n * x) (mul_zero _)
  let v (n) := convolution f (u n) (ContinuousLinearMap.mul ℝ ℂ) volume
  have e (n z) : laplace (v n) z = laplace f z * laplace g (z / a n) := by
    change laplace (convolution _ _ (ContinuousLinearMap.mul ℂ ℂ) _) _ = _
    rw [laplace_mul_convolution (laplaceIntegrable_of_compact hf hc _)
      (laplaceIntegrable_of_compact (hu n).continuous (huc n) _)]
    unfold u
    rw [laplace_const_mul, laplace_comp_mul_left (hp n).ne', abs_of_pos (hp n), real_smul,
      ofReal_inv, mul_inv_cancel_left₀ (ofReal_ne_zero.mpr (hp n).ne')]
  refine ⟨v, fun n ↦ (huc n).contDiff_convolution_right _ hf.locallyIntegrable (hu n),
    fun n ↦ hc.convolution _ (huc n), fun z ↦ ?_, fun σ ↦ ?_⟩
  · simp_rw [e]
    have h0 : Tendsto (fun n ↦ z / a n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, a] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).ofReal.const_mul z)
    simpa only [Function.comp_def, hg1, mul_one] using
      (((differentiable_laplace_of_compact hg.continuous hgc).continuous.tendsto 0).comp h0).const_mul
      (laplace f z)
  · have hi := laplaceIntegrable_of_compact hg.continuous hgc
    obtain ⟨C, hC⟩ := bounded_laplace (hi (↑(-|σ|))) (hi (↑|σ|))
    refine ⟨C, fun n z hz ↦ ?_⟩
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
    rw [div_ofReal_re, hz, ofReal_re, ofReal_re]
    apply abs_le.mp
    rw [abs_div, abs_of_pos (hp n)]
    exact div_le_self (abs_nonneg _) (ha n)

namespace ExplicitData

lemma eventually_ok (D : ExplicitData) :
    ∀ᶠ σ : ℝ in atTop, ∀ μ ∈ D.pos + D.neg, 0 < (1/2+(μ+σ)).re := by
  generalize D.pos + D.neg = s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons μ s ih =>
    filter_upwards [ih, eventually_ge_atTop (-μ.re)] with σ hs h a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · norm_num; linarith
    exact hs a ha

lemma IsAnalytic.eventually_summable {D : ExplicitData} (hd : D.IsAnalytic) :
    ∀ᶠ σ : ℝ in atTop, Summable (D.primeExp σ) := by
  obtain ⟨_,_,_,_,s,hs,h⟩ := hd
  filter_upwards [hs] with σ hσ
  exact (@h σ hσ).1

end ExplicitData

namespace LaplaceApprox

variable {D : ExplicitData} {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ} (h : LaplaceApprox u f)
include h

lemma mirror : LaplaceApprox (fun n x ↦ conj (u n (-x))) (fun x ↦ conj (f (-x))) where
  tendsto z := by
    simp_rw [laplace_conj, laplace_comp_neg]
    exact (h.tendsto _).star
  bound σ := by
    obtain ⟨C,hC⟩ := h.bound (-σ)
    simp_rw [laplace_conj, laplace_comp_neg, norm_conj]
    exact ⟨C, fun n z hz ↦ hC _ _ (by simp [hz])⟩

lemma half (hu : ∀ n, IsWeilTest (u n)) (hf : IsWeilTest f)
    (hd : D.IsAnalytic) : Tendsto (fun n ↦ D.half (u n)) atTop (𝓝 (D.half f)) := by
  obtain ⟨σ, hs, ha⟩ := (hd.eventually_summable.and D.eventually_ok).exists
  let F := fun g (t : ℝ) ↦ D.logLaw (σ+I*t) * laplace g (σ+I*t)
  have e {g} (hg : IsWeilTest g) : HasIntegralValue volume (F g) (2*π * D.half g) :=
    D.halfInversion (hg.inverts_vertical _) hs ha (fun _ _ ↦ hg.traceTest.archIntegrable _)
  obtain ⟨C,hC⟩ := h.bound σ
  have ht : Tendsto (fun n ↦ ∫ t, F (u n) t) atTop (𝓝 (∫ t, F f t)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (e (hu n)).1.aestronglyMeasurable) ((e hf).1.norm.mul_const C)
      (fun n ↦ Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun t ↦ (h.tendsto _).const_mul _)
    dsimp [F]
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ _ (by simp)) (norm_nonneg _)
  simp_rw [fun n ↦ (e (hu n)).2, (e hf).2] at ht
  have hπ : 2 * (π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  simpa only [inv_mul_cancel_left₀ hπ] using ht.const_mul (2*(π : ℂ))⁻¹

lemma trace (hu : ∀ n, IsWeilTest (u n)) (hf : IsWeilTest f)
    (hd : D.IsAnalytic) : Tendsto (fun n ↦ D.trace (u n)) atTop (𝓝 (D.trace f)) :=
  (h.half hu hf hd).add (h.mirror.half (fun n ↦ (hu n).comp_neg.conj) hf.comp_neg.conj hd).star

open Explicit

lemma tsum {w : ℝ → ℂ} (hs : Summable (fun t ↦ w t * angFT f t)) :
    Tendsto (fun n ↦ ∑' t, w t * angFT (u n) t) atTop (𝓝 (∑' t, w t * angFT f t)) := by
  obtain ⟨C,hC⟩ := h.bound 0
  refine tendsto_tsum_of_dominated_convergence (hs.norm.mul_right C)
    (fun t ↦ (h.tendsto (I*t)).const_mul _)
    (Eventually.of_forall fun n t ↦ ?_)
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n (I*t) (by simp)) (norm_nonneg _)

lemma polar (p : Multiset (ℂ × ℂ)) :
    Tendsto (fun n ↦ polarTerm p (u n)) atTop (𝓝 (polarTerm p f)) := by
  unfold polarTerm
  induction p using Multiset.induction_on with
  | empty => exact tendsto_const_nhds
  | @cons a p ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ((h.tendsto _).const_mul _).add ih

end LaplaceApprox

open Explicit in
/-- Any spectral trace identity extends from smooth compactly supported tests to Weil
tests with absolutely summable RHS. -/
theorem ExplicitData.IsAnalytic.trace_eq {D : ExplicitData} (hd : D.IsAnalytic)
    {p : Multiset (ℂ × ℂ)} {w : ℝ → ℂ}
    (h : ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g →
      D.trace g = polarTerm p g + ∑' t, w t * angFT g t)
    {f} (hf : IsWeilTest f) (hs : Summable (fun t ↦ w t * angFT f t)) :
    D.trace f = polarTerm p f + ∑' t, w t * angFT f t := by
  obtain ⟨u,hu,hc,ha⟩ := exists_laplaceApprox hf.continuous hf.hasCompactSupport
  exact tendsto_nhds_unique_of_eventuallyEq
    (ha.trace (fun n ↦ .of_contDiff (hu n) (hc n)) hf hd) ((ha.polar p).add (ha.tsum hs))
    (Eventually.of_forall fun n ↦ h _ (hu n) (hc n))

lemma IsWeilTest.integrable_angFT {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : IsWeilTest f) (hμ : HasUnitBound μ (fun t ↦ Real.log (2 + |t|))) :
    Integrable (angFT f) μ := by
  obtain ⟨C,-,hC⟩ := hf.decay_rpow 0
  refine ((hμ.integrable_neg_rpow_log (by norm_num : (1:ℝ) < 2)).const_mul C).mono'
    (continuous_angFT f).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  simpa [laplace_I_mul] using hC t

end OAI.NumberTheory.Langlands
