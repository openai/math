module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Signed
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Calculus for the Laplacian

Coordinate formulas, conformal change, integration by parts, and
cutoffs bounding positive curvature.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

namespace Plane

open Complex (I)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {z : ℂ} {u : ℂ → F}

@[expose] def D (v : ℂ) (u : ℂ → F) (z : ℂ) := fderiv ℝ u z v

lemma D_support (v) : tsupport (D v u) ⊆ tsupport u := tsupport_fderiv_apply_subset ℝ _

lemma D_smooth {m n : ℕ∞ω} (hu : ContDiffAt ℝ n u z) (h : m + 1 ≤ n) (v) :
    ContDiffAt ℝ m (D v u) z :=
  (hu.fderiv_right h).clm_apply contDiffAt_const

lemma DD_eq (hu : ContDiffAt ℝ 2 u z) (v) :
    D v (D v u) z = fderiv ℝ (fderiv ℝ u) z v v := by
  unfold D
  have h := (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

lemma lapD (hu : ContDiffAt ℝ 2 u z) :
    Δ u z = D 1 (D 1 u) z + D I (D I u) z := by
  rw [DD_eq hu, DD_eq hu, laplacian_eq_iteratedFDeriv_complexPlane]
  beta_reduce
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  rfl

variable {g : ℂ → ℂ} {f φ : ℂ → ℝ}

private lemma DD_comp (hu : ContDiffAt ℝ 2 u (g z)) (hg : ContDiffAt ℝ 2 g z) (v) :
    D v (D v (u ∘ g)) z = fderiv ℝ u (g z) (D v (D v g) z)
      + fderiv ℝ (fderiv ℝ u) (g z) (D v g z) (D v g z) := by
  have he : D v (u ∘ g) =ᶠ[𝓝 z] fun w => ((fderiv ℝ u ∘ g) w) (D v g w) := by
    filter_upwards [hg.eventually (by decide),
      hg.continuousAt.eventually (hu.eventually (by decide))] with w h1 h2
    rw [D, fderiv_comp w (h2.differentiableAt (by decide)) (h1.differentiableAt (by decide))]
    rfl
  have hd := ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp z
    (hg.differentiableAt (by decide)).hasFDerivAt
  have hd2 := ((D_smooth (m := 1) hg le_rfl v).differentiableAt one_ne_zero).hasFDerivAt
  rw [D, ((hd.clm_apply hd2).congr_of_eventuallyEq he).fderiv]
  rfl

private lemma trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a : ℂ) :
    B a a + B (I*a) (I*a) = ‖a‖^2 * (B 1 1 + B I I) := by
  have h₁ : a.re • (1:ℂ) + a.im • I = a := by apply Complex.ext <;> simp
  have h₂ : (-a.im) • (1:ℂ) + a.re • I = I*a := by apply Complex.ext <;> simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  conv_lhs =>
    lhs; rw [← h₁]
  rw [← h₂]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

lemma lap_comp (hf : ContDiffAt ℝ 2 f (g z)) (hg : AnalyticAt ℂ g z) :
    Δ (f ∘ g) z = ‖deriv g z‖^2 * Δ f (g z) := by
  have ha := hg.harmonicAt
  have hc := ha.1
  have hd (v : ℂ) : D v g z = v * deriv g z := by
    rw [D, (hg.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  rw [lapD (hf.comp z hc), DD_comp hf hc, DD_comp hf hc, add_add_add_comm, ← map_add,
    ← lapD hc, show Δ g z = 0 from ha.2.self_of_nhds, map_zero, zero_add, hd, hd, one_mul,
    trace, lapD hf, DD_eq hf, DD_eq hf]

variable {K : Set ℂ}

private lemma parts (hc : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 1 f z)
    (hp : ∀ z, ContDiffAt ℝ 1 φ z) (ht : tsupport φ ⊆ K) (v) :
    (∫ z, f z * D v φ z) = -(∫ z, D v f z * φ z) ∧
    Integrable (fun z => f z * D v φ z) ∧ Integrable (fun z => D v f z * φ z) := by
  have hi {n m : ℕ∞ω} {F G : ℂ → ℝ} (hF : ∀ z ∈ K, ContDiffAt ℝ n F z)
      (hG : ∀ z, ContDiffAt ℝ m G z) (h : tsupport G ⊆ K) :
      Integrable (fun z => F z * G z) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp ?_
    · intro z (hz : F z * G z ≠ 0)
      exact h (subset_tsupport _ (right_ne_zero_of_mul hz))
    · exact ContinuousOn.integrableOn_compact hc
        (fun z hz => ((hF z hz).continuousAt.mul (hG z).continuousAt).continuousWithinAt)
  have h1 := hi hf (fun z => D_smooth (m := 0) (hp z) (by decide) v) ((D_support v).trans ht)
  have h2 := hi (fun z hz => D_smooth (m := 0) (hf z hz) (by decide) v) hp ht
  refine ⟨?_,h1,h2⟩
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 (hi hf hp ht)
    (fun z hz => (hf z (ht hz)).differentiableAt one_ne_zero)
    (fun z _ => (hp z).differentiableAt one_ne_zero)

lemma parts_lap (hf : ∀ z ∈ tsupport φ, ContDiffAt ℝ 2 f z)
    (hp : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ z, f z * Δ φ z) = ∫ z, Δ f z * φ z := by
  have h1 (v) := parts hc (fun z hz => (hf z hz).of_le (by decide))
    (fun z => D_smooth hp.contDiffAt le_rfl v) (D_support _) v
  have h2 (v) := parts hc (fun z hz => D_smooth (hf z hz) le_rfl v)
    (fun _ => hp.contDiffAt.of_le (by decide)) Subset.rfl v
  have hl (z) : f z * Δ φ z = f z * D 1 (D 1 φ) z + f z * D I (D I φ) z := by
    rw [lapD hp.contDiffAt, mul_add]
  have hr (z) : Δ f z * φ z = D 1 (D 1 f) z * φ z + D I (D I f) z * φ z := by
    by_cases hz : z ∈ tsupport φ
    · rw [lapD (hf z hz), add_mul]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp_rw [hl, hr]
  rw [integral_add (h1 _).2.1 (h1 _).2.1, integral_add (h2 _).2.2 (h2 _).2.2,
    (h1 _).1, (h2 _).1, (h1 _).1, (h2 _).1, neg_neg, neg_neg]

end Plane

theorem HasHarmonicRep.hasCurvature_proof {f : ℂ → ℝ} {s : Set ℂ}
    (hf : HasHarmonicRep f s) (hs : IsOpen s) : HasCurvature f 0 s := by
  obtain ⟨g,hg,he⟩ := hf
  apply HasCurvature.congr _ he.symm
  refine ⟨hs, hg.continuousOn.locallyIntegrableOn hs.measurableSet, .zero,
    fun φ hd hc ht => ?_⟩
  rw [Plane.parts_lap (fun z hz => (hg z (ht hz)).1) (hd.of_le (by decide)) hc]
  have hh (z) : Δ g z * φ z = 0 := by
    by_cases hz : z ∈ tsupport φ
    · exact mul_eq_zero_of_left (hg z (ht hz)).2.self_of_nhds _
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hz)
  simp [hh]

private theorem cutoffs :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (r : ℝ), 0 < r →
      ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ closedBall z (2*r) ∧
        (∀ w, 0 ≤ φ w) ∧ (∀ w ∈ closedBall z r, φ w = 1) ∧
        (∀ w, |Δ φ w| ≤ C / r^2) := by
  let b : ContDiffBump (0:ℂ) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : ℂ → ℝ) := b.contDiff
  have hb2 : ContDiff ℝ 2 (b : ℂ → ℝ) := hb.of_le (by decide)
  have hc : HasCompactSupport (Δ (b : ℂ → ℝ)) :=
    b.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset _))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous (continuous_laplacian hb2)
  refine ⟨max 1 C, by positivity, fun z r hr => ?_⟩
  let g : ℂ → ℂ := fun w => (w - z) / r
  have hg (w) : AnalyticAt ℂ g w := by unfold g; fun_prop
  have hm {w : ℂ} {R : ℝ} : g w ∈ closedBall 0 R ↔ w ∈ closedBall z (R*r) := by
    simp [mem_closedBall, dist_eq_norm, g, abs_of_pos hr, div_le_iff₀ hr]
  refine ⟨b ∘ g, hb.comp (by unfold g; fun_prop), ?_, fun _ => b.nonneg, ?_, ?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro w (hw : b (g w) ≠ 0)
    have hw' : g w ∈ tsupport b := subset_tsupport _ hw
    rw [b.tsupport_eq] at hw'
    exact hm.mp hw'
  · intro w hw
    exact b.one_of_mem_closedBall (hm.mpr (by simpa [b] using hw))
  · intro w
    have hd : ‖deriv g w‖ = 1/r := by
      rw [(((hasDerivAt_id' w).sub_const z).div_const (r : ℂ)).deriv]
      simp [abs_of_pos hr]
    rw [Plane.lap_comp hb2.contDiffAt (hg w), hd, abs_mul, abs_of_nonneg (sq_nonneg _),
      div_pow, one_pow, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((hC _).trans (le_max_right ..)) (by positivity)

theorem bound_mass_closedBall_proof :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℂ → ℝ} {μ : Measure ℂ} {s : Set ℂ}, HasCurvature f (.ofMeasure μ) s →
        ∀ (z : ℂ) (r : ℝ), 0 < r → closedBall z (2*r) ⊆ s →
          μ.real (closedBall z r) ≤ C / r^2 * ∫ w in closedBall z (2*r), |f w| := by
  obtain ⟨C,hC,h⟩ := cutoffs
  refine ⟨C / (2*π), by positivity, ?_⟩
  intro f μ s hf z r hr hs
  obtain ⟨φ,hd,ht,hn,he,hb⟩ := h z r hr
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) ht
  have hi : Integrable φ μ := by
    simpa using hf.finite.integrable hd.continuous hc (ht.trans hs)
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (cutoff_lower measurableSet_closedBall hi hn he)
  rw [ENNReal.toReal_ofReal (integral_nonneg hn)] at hl
  refine hl.trans ?_
  apply le_of_mul_le_mul_left _ two_pi_pos
  rw [← Mass.integral_ofMeasure, ← hf.test φ hd hc (ht.trans hs), ← mul_assoc,
    show 2 * π * (C / (2*π) / r^2) = C / r^2 by field_simp,
    ← integral_const_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall z (2*r))]
  · apply integral_mono (integrable_test hf.locallyIntegrable hd hc (ht.trans hs)).integrableOn
    · exact ((hf.locallyIntegrable.integrableOn_compact_subset hs
        (isCompact_closedBall ..)).abs).const_mul _
    · intro w
      dsimp
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb w) (abs_nonneg _)
  · intro w hw
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun h' => hw (ht (tsupport_laplacian_subset _ h'))))

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
