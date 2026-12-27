module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Metric Topology Complex InnerProductSpace MeasureTheory

noncomputable section

namespace BSD.P5

namespace Unique
@[expose] def grad (h : ℂ → ℝ) (z : ℂ) : ℂ :=
  fderiv ℝ h z 1 - I * fderiv ℝ h z I

private lemma grad_norm (h : ℂ → ℝ) (z : ℂ) : ‖grad h z‖ ≤ 2 * ‖fderiv ℝ h z‖ := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_real, norm_mul, norm_I, norm_real, one_mul, two_mul]
  exact add_le_add (by simpa using (fderiv ℝ h z).le_opNorm 1) (by simpa using (fderiv ℝ h z).le_opNorm I)

private lemma fderiv_zero {h : ℂ → ℝ} {z : ℂ} (hh : grad h z = 0) : fderiv ℝ h z = 0 := by
  have h1 := congr_arg re hh
  have h2 := congr_arg im hh
  simp [grad] at h1 h2
  ext v
  rw [show v = v.re • (1 : ℂ) + v.im • I by simp]
  rw [map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]
  rfl

open Chart

@[expose] def UnitGrowth (h : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ z, closedBall z 1 ⊆ U →
    (∫ w in closedBall z 1, |h w|) ≤ C * (1 + ‖z‖) ^ n

/-- Pull the gradient back to the half plane and normalize it down to a
bounded analytic function. Thus to prove constancy it suffices to show
every such function under natural growth/zero-set side conditions is zero. -/
lemma constant_of_pull {h : ℂ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hh : HarmonicOnNhd h (region s)) (hg : UnitGrowth h (region s))
    (test : let P (z : ℂ) := phi (z + ((s+2:ℝ):ℂ))
            ∀ (g : ℂ → ℂ) (M K : ℝ), 0 < M → 0 < K →
              AnalyticOnNhd ℂ g {z | 0 < z.re} →
              (∀ z : ℂ, 0 < z.re → ‖g z‖ ≤ M) →
              (∀ z : ℂ, 0 < z.re → closedBall (P z) 1 ⊆ region s ∧
                ‖g z‖ ≤ K * ∫ w in closedBall (P z) 1, |h w|) →
              (∀ z, grad h (P z) = 0 → g z = 0) →
              ∀ z : ℂ, 0 < z.re → g z = 0) :
    ∃ c, EqOn h (fun _ => c) (region s) := by
  obtain ⟨C, hC, n, hgrow⟩ := hg
  obtain ⟨K, hK, hgrad⟩ := P3.Potential.exists_fderiv_bound
  let A := ((s + 2 : ℝ) : ℂ)
  let g (z : ℂ) := grad h (phi (z + A)) / (z + A) ^ n
  have high {z : ℂ} (hz : 0 < z.re) : s + 1 < (z + A).re := by
    rw [add_re, ofReal_re]
    linarith only [hz]
  have right {z : ℂ} (hz : 0 < z.re) : s < (z + A).re := by linarith only [high hz]
  have far {z : ℂ} (hz : 0 < z.re) : 1 ≤ ‖z + A‖ := by
    linarith only [high hz, hs, re_le_norm (z + A)]
  have nz {z : ℂ} (hz : 0 < z.re) : (z + A) ^ n ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (one_pos.trans_le (far hz)))
  have sub {z : ℂ} (hz : 0 < z.re) : closedBall (phi (z + A)) 1 ⊆ region s :=
    (closedBall_subset_ball (by linarith only [high hz])).trans (ball_phi_subset hs (right hz))
  have est {z : ℂ} (hz : 0 < z.re) :
      ‖g z‖ ≤ 2 * (K * ∫ w in closedBall (phi (z + A)) 1, |h w|) / ‖z + A‖ ^ n := by
    dsimp only [g]
    rw [norm_div, norm_pow]
    gcongr
    apply (grad_norm _ _).trans
    gcongr
    simpa using hgrad one_pos (hh.mono (sub hz))
  have zero : ∀ z : ℂ, 0 < z.re → g z = 0 := by
    refine test g (2 * (K * (C * 21^n))) (2*K) (by positivity) (by positivity) ?_ ?_ ?_ ?_
    · refine DifferentiableOn.analyticOnNhd ?_ (isOpen_half _)
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      refine DifferentiableAt.div ?_ (by fun_prop) (nz hz)
      have hd : DifferentiableAt ℂ (grad h) (phi (z + A)) :=
        HarmonicAt.differentiableAt_complex_partial (hh _ (phi_mem (right hz)))
      exact hd.comp z ((analyticAt_phi (hs.trans_lt (right hz))).differentiableAt.comp z
        (differentiableAt_id.add_const _))
    · intro z hz
      apply (est hz).trans
      rw [div_le_iff₀ (pow_pos (one_pos.trans_le (far hz)) _), mul_assoc, mul_assoc K,
        mul_assoc C, ← mul_pow]
      gcongr
      apply (hgrow _ (sub hz)).trans
      gcongr
      linarith only [norm_phi_le (z + A), far hz]
    · intro z hz
      refine ⟨sub hz, (est hz).trans ?_⟩
      rw [mul_assoc]
      exact div_le_self (by positivity) (one_le_pow₀ (far hz))
    · intro z he
      unfold g; rw [he,zero_div]
  have hdz : EqOn (fderiv ℝ h) 0 (region (s + 2)) := by
    rintro _ ⟨w, hw : s + 2 < w.re, rfl⟩
    apply fderiv_zero
    have hz : 0 < (w - A).re := by rwa [sub_re, ofReal_re, sub_pos]
    have := (div_eq_zero_iff.mp (zero _ hz)).resolve_right (nz hz)
    simpa only [sub_add_cancel] using this
  have ha : AnalyticOnNhd ℝ h (region s) := fun z hz => HarmonicAt.analyticAt (hh z hz)
  have hs' : 0 ≤ s + 2 := by positivity
  have hsub : region (s + 2) ⊆ region s := region_anti (by linarith)
  obtain ⟨x, hx⟩ := region_nonempty (s + 2)
  have const : EqOn h (fun _ => h x) (region s) := by
    refine ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (isPathConnected_region hs).isConnected.isPreconnected (hsub hx) ?_
    filter_upwards [(isOpen_region hs').eventually_mem hx] with z hz
    exact (isOpen_region hs').is_const_of_fderiv_eq_zero
      (isPathConnected_region hs').isConnected.isPreconnected
      (ha.differentiableOn.mono hsub) hdz hz hx
  exact ⟨_, const⟩

end Unique
end BSD.P5

end
end OAI.NumberTheory.BirchSwinnertonDyer
