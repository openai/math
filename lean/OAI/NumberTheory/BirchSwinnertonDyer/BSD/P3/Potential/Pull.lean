module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Weak
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Pullback under injective conformal maps
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

variable {s t : Set ℂ} {g : ℂ → ℂ}

private lemma inverse_exists (hs : IsOpen s) (hg : AnalyticOnNhd ℂ g s)
    (hd : ∀ z ∈ s, deriv g z ≠ 0) (hi : InjOn g s) :
    IsOpen (g '' s) ∧ ∃ p, LeftInvOn p g s ∧ AnalyticOnNhd ℂ p (g '' s) := by
  have he := hi.leftInvOn_invFunOn
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, _, he, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [← (hg z hz).hasStrictDerivAt.map_nhds_eq (hd z hz)]
    exact image_mem_map (hs.mem_nhds hz)
  · rintro _ ⟨z,hz,rfl⟩
    apply (analyticAt_comp_iff_of_deriv_ne_zero (hg z hz) (hd z hz)).mp
    refine analyticAt_id.congr ?_
    filter_upwards [hs.mem_nhds hz] with w hw using (he hw).symm

theorem AEOn.comp_proof {f h : ℂ → ℝ} {s t : Set ℂ} {g : ℂ → ℂ}
    (he : AEOn f h t) (hs : IsOpen s) (_ht : IsOpen t)
    (hg : AnalyticOnNhd ℂ g s) (hd : ∀ z ∈ s, deriv g z ≠ 0) (hi : InjOn g s)
    (hm : MapsTo g s t) : AEOn (f ∘ g) (h ∘ g) s := by
  obtain ⟨ho,p,hp,ha⟩ := inverse_exists hs hg hd hi
  let B := {z | ¬ (z ∈ g '' s → f z = h z)}
  have hB : volume B = 0 := ae_iff.mp
    ((ae_restrict_iff' ho.measurableSet).mp (he.mono hm.image_subset))
  have hb : B ⊆ g '' s := fun _ hz => (Classical.not_imp.mp hz).1
  have hpb := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (((ha.mono hb).differentiableOn).restrictScalars ℝ) hB
  refine (ae_restrict_iff' hs.measurableSet).mpr (ae_iff.mpr (measure_mono_null ?_ hpb))
  intro z hz
  obtain ⟨hz,hne⟩ := Classical.not_imp.mp hz
  exact ⟨g z, Classical.not_imp.mpr ⟨mem_image_of_mem _ hz,hne⟩, hp hz⟩

private lemma det_eq {z} (hg : AnalyticAt ℂ g z) :
    |(fderiv ℝ g z).det| = ‖deriv g z‖^2 := by
  rw [(hg.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

private lemma derWithin {z} (h : AnalyticAt ℂ g z) :
    HasFDerivWithinAt g (fderiv ℝ g z) s z :=
  (h.differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt

private lemma local_comp {f : ℂ → ℝ} (hf : LocallyIntegrableOn f t)
    (hs : IsOpen s) (hg : AnalyticOnNhd ℂ g s)
    (hd : ∀ z ∈ s, deriv g z ≠ 0) (hi : InjOn g s)
    (hm : MapsTo g s t) : LocallyIntegrableOn (f ∘ g) s := by
  rw [locallyIntegrableOn_iff hs.isLocallyClosed]
  intro K hKs hK
  have h := hf.integrableOn_compact_subset (hm.mono_left hKs).image_subset
    (hK.image_of_continuousOn (hg.continuousOn.mono hKs))
  have hin := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK.measurableSet
    (fun z hz => derWithin (hg z (hKs hz))) (hi.mono hKs) f).mp h
  have hn (z) (hz : z ∈ K) : ‖deriv g z‖^2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hd z (hKs hz)))
  have hc : ContinuousOn (fun z => (‖deriv g z‖^2)⁻¹) K := fun z hz =>
    ((((hg z (hKs hz)).deriv.continuousAt.norm.pow 2).inv₀ (hn z hz))).continuousWithinAt
  refine (IntegrableOn.continuousOn_mul hc hin hK).congr_fun ?_ hK.measurableSet
  intro z hz
  beta_reduce
  rw [det_eq (hg z (hKs hz)), smul_eq_mul, inv_mul_cancel_left₀ (hn z hz)]
  rfl

private lemma test_transport (hg : AnalyticOnNhd ℂ g s)
    (ho : IsOpen (g '' s)) {p} (hp : LeftInvOn p g s)
    (ha : AnalyticOnNhd ℂ p (g '' s))
    {φ : ℂ → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ s) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ g '' s ∧
      EqOn φ (ψ ∘ g) s ∧
      ∀ σ : Measure ℂ, (∫ z, φ z ∂((σ.restrict (g '' s)).map p)) = ∫ z, ψ z ∂σ := by
  let ψ := (g '' s).indicator (φ ∘ p)
  have he : EqOn φ (ψ ∘ g) s := by
    intro z hz
    simp [ψ, mem_image_of_mem g hz, hp hz]
  have hK : IsCompact (g '' tsupport φ) := IsCompact.image_of_continuousOn hc (hg.continuousOn.mono ht)
  have hψ : tsupport ψ ⊆ g '' tsupport φ := by
    apply closure_minimal _ hK.isClosed
    intro w (hw : ψ w ≠ 0)
    have hw' : w ∈ g '' s := by
      by_contra hn
      exact hw (indicator_of_notMem hn _)
    obtain ⟨z,hz,rfl⟩ := hw'
    exact mem_image_of_mem _ (subset_tsupport _ ((he hz).trans_ne hw))
  have hsub := hψ.trans (image_mono ht)
  refine ⟨ψ, contDiff_iff_contDiffAt.mpr ?_,
    hK.of_isClosed_subset (isClosed_tsupport _) hψ, hsub, he, ?_⟩
  · intro w
    by_cases hw : w ∈ g '' s
    · apply (hd.contDiffAt.comp w ((ha w hw).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hw] with _ hx using indicator_of_mem hx _
    · have hn : w ∉ tsupport ψ := fun h => hw (hsub h)
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hn] with _ hx using
        image_eq_zero_of_notMem_tsupport hx
  · intro σ
    rw [integral_map (ha.continuousOn.aemeasurable ho.measurableSet)
      hd.continuous.aestronglyMeasurable]
    exact (integral_indicator ho.measurableSet).symm

private lemma test_eq (hs : IsOpen s) (hg : AnalyticOnNhd ℂ g s) (hi : InjOn g s)
    {φ ψ : ℂ → ℝ} (hd : ContDiff ℝ ∞ ψ) (ht : tsupport φ ⊆ s)
    (hu : tsupport ψ ⊆ g '' s) (he : EqOn φ (ψ ∘ g) s) (f : ℂ → ℝ) :
    (∫ z, (f ∘ g) z * Δ φ z) = ∫ z, f z * Δ ψ z := by
  have h {B : Set ℂ} {p : ℂ → ℝ} (q : ℂ → ℝ) (hp : tsupport p ⊆ B) :
      (∫ z in B, q z * Δ p z) = ∫ z, q z * Δ p z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport (fun hw => hz (hp (tsupport_laplacian_subset _ hw)))))
  rw [← h _ ht, ← h _ hu, integral_image_eq_integral_abs_det_fderiv_smul volume
    hs.measurableSet (fun z hz => derWithin (hg z hz)) hi]
  apply setIntegral_congr_fun hs.measurableSet
  intro z hz
  have hp : φ =ᶠ[𝓝 z] ψ ∘ g := by
    filter_upwards [hs.mem_nhds hz] with _ hw using he hw
  beta_reduce
  rw [(laplacian_congr_nhds hp).eq_of_nhds, det_eq (hg z hz),
    Plane.lap_comp (hd.of_le (by decide)).contDiffAt (hg z hz), comp_apply, smul_eq_mul]
  ring

theorem HasCurvature.pullback_proof {f : ℂ → ℝ} {μ : Mass} {s t : Set ℂ} {g : ℂ → ℂ}
    (hf : HasCurvature f μ t) (hs : IsOpen s) (hg : AnalyticOnNhd ℂ g s)
    (hd : ∀ z ∈ s, deriv g z ≠ 0) (hi : InjOn g s) (hm : MapsTo g s t) :
    ∃ ν : Mass, HasCurvature (f ∘ g) ν s ∧
      (∀ K, IsCompact K → K ⊆ s → ν.pos K = μ.pos (g '' K)) ∧
      (∀ K, IsCompact K → K ⊆ s → ν.neg K = μ.neg (g '' K)) := by
  obtain ⟨ho,p,hp,ha⟩ := inverse_exists hs hg hd hi
  have ep (σ : Measure ℂ) :
      Mass.mapMeasure (σ.restrict (g '' s)) p = (σ.restrict (g '' s)).map p :=
    Mass.mapMeasure_eq (ha.continuousOn.aemeasurable ho.measurableSet)
  have he (σ : Measure ℂ) (K) (hK : IsCompact K) (hKs : K ⊆ s) :
      Mass.mapMeasure (σ.restrict (g '' s)) p K = σ (g '' K) := by
    rw [ep, Measure.map_apply_of_aemeasurable (ha.continuousOn.aemeasurable ho.measurableSet)
      hK.measurableSet, Measure.restrict_apply' ho.measurableSet]
    congr 1
    ext w
    constructor
    · rintro ⟨hw,z,hz,rfl⟩
      rw [mem_preimage, hp hz] at hw
      exact mem_image_of_mem _ hw
    · rintro ⟨z,hz,rfl⟩
      exact ⟨by rwa [mem_preimage, hp (hKs hz)], mem_image_of_mem _ (hKs hz)⟩
  refine ⟨(μ.restrict (g '' s)).map p,
    ⟨hs, local_comp hf.locallyIntegrable hs hg hd hi hm, ⟨?_, ?_⟩, ?_⟩, he _, he _⟩
  · intro K hK hKs
    rw [Mass.pos_map, Mass.pos_restrict, he _ K hK hKs]
    exact hf.finite.pos (hK.image_of_continuousOn (hg.continuousOn.mono hKs))
      (hm.mono_left hKs).image_subset
  · intro K hK hKs
    rw [Mass.neg_map, Mass.neg_restrict, he _ K hK hKs]
    exact hf.finite.neg (hK.image_of_continuousOn (hg.continuousOn.mono hKs))
      (hm.mono_left hKs).image_subset
  · intro φ hd hc ht
    obtain ⟨ψ,hd',hc',ht',he',hint⟩ := test_transport hg ho hp ha hd hc ht
    rw [test_eq hs hg hi hd' ht ht' he', hf.test ψ hd' hc' (ht'.trans hm.image_subset)]
    simp only [Mass.integral, Mass.pos_map, Mass.neg_map, Mass.pos_restrict, Mass.neg_restrict,
      ep, hint]

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
