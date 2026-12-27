module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Mass.Mass

/-! # Potentials: basic curvature calculus and a.e. equality -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

variable {f g h φ : ℂ → ℝ} {μ ν : Mass} {s t : Set ℂ} {z : ℂ}

lemma continuous_laplacian (h : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have h' := h.continuous_iteratedFDeriv (m := 2) (by simp)
  exact (h'.eval continuous_const).add (h'.eval continuous_const)

lemma tsupport_laplacian_subset (f : ℂ → ℝ) : tsupport (Δ f) ⊆ tsupport f := by
  intro z
  contrapose!
  rw [notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
  exact fun h => (laplacian_congr_nhds h).trans
    (Filter.EventuallyEq.of_eq (laplacian_const (c := (0 : ℝ))))

lemma integrable_test (hf : LocallyIntegrableOn f s) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ s) :
    Integrable (fun z => f z * Δ φ z) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact ((hf.mono_set hs).integrableOn_isCompact hc).mul_continuousOn
      (continuous_laplacian (hφ.of_le (WithTop.coe_le_coe.mpr le_top))).continuousOn hc
  · exact (support_mul_subset_right _ _).trans
      ((subset_tsupport _).trans (tsupport_laplacian_subset φ))

@[simp] lemma aeOn_univ : AEOn f g univ ↔ f =ᵐ[volume] g := by simp [AEOn]

namespace AEOn

lemma refl (f : ℂ → ℝ) (s : Set ℂ) : AEOn f f s := EventuallyEq.rfl

lemma symm (hfg : AEOn f g s) : AEOn g f s := EventuallyEq.symm hfg

lemma trans (hfg : AEOn f g s) (hgh : AEOn g h s) : AEOn f h s :=
  EventuallyEq.trans hfg hgh

lemma mono (hfg : AEOn f g s) (hts : t ⊆ s) : AEOn f g t :=
  ae_restrict_of_ae_restrict_of_subset hts hfg

lemma of_eqOn (hs : IsOpen s) (hfg : EqOn f g s) : AEOn f g s :=
  (ae_restrict_mem hs.measurableSet).mono fun _ hx => hfg hx

lemma eqOn (hfg : AEOn f g s) (hs : IsOpen s) (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    EqOn f g s :=
  Measure.eqOn_of_ae_eq hfg hf hg (by rw [hs.interior_eq]; exact subset_closure)

lemma germ (hfg : AEOn f g s) (hs : IsOpen s) (hz : z ∈ s) : f =ᶠ[𝓝 z ⊓ ae volume] g := by
  apply EventuallyEq.filter_mono hfg
  rw [ae_restrict_eq hs.measurableSet, inf_comm]
  exact inf_le_inf_left _ (le_principal_iff.mpr (hs.mem_nhds hz))

lemma of_germ (hs : IsOpen s) (hg : ∀ z ∈ s, f =ᶠ[𝓝 z ⊓ ae volume] g) : AEOn f g s := by
  have h : ∀ z ∈ s, ∃ u ∈ 𝓝[s] z, ∀ᵐ w ∂volume, w ∈ u → f w = g w := by
    intro z hz
    obtain ⟨u, hu, v, hv, he⟩ := mem_inf_iff.mp (hg z hz)
    exact ⟨u, mem_nhdsWithin_of_mem_nhds hu,
      mem_of_superset hv fun w hw hw' => he.ge ⟨hw', hw⟩⟩
  choose! u hu hae using h
  obtain ⟨t, hts, ht, hc⟩ := TopologicalSpace.countable_cover_nhdsWithin hu
  let : Countable t := ht
  have ht' : ∀ᵐ w ∂volume, ∀ z : t, w ∈ u z → f w = g w :=
    ae_all_iff.mpr fun z => hae _ (hts z.2)
  apply (ae_restrict_iff' hs.measurableSet).mpr
  filter_upwards [ht'] with w hw hws
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (hc hws)
  exact hw ⟨z, hz⟩ hwz

end AEOn

lemma germ_iff : f =ᶠ[𝓝 z ⊓ ae volume] g ↔ ∃ s : Set ℂ, z ∈ s ∧ IsOpen s ∧ AEOn f g s := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, he⟩ := mem_inf_iff.mp h
    refine ⟨interior u, mem_interior_iff_mem_nhds.mpr hu, isOpen_interior,
      (ae_restrict_iff' isOpen_interior.measurableSet).mpr ?_⟩
    exact mem_of_superset hv fun w hw hw' => he.ge ⟨interior_subset hw', hw⟩
  · rintro ⟨s, hz, hs, he⟩
    exact he.germ hs hz

namespace HasCurvature

lemma mono (hf : HasCurvature f μ s) (ht : IsOpen t) (hts : t ⊆ s) :
    HasCurvature f μ t :=
  ⟨ht, hf.locallyIntegrable.mono_set hts, hf.finite.mono hts,
    fun φ hφ hc hs => hf.test φ hφ hc (hs.trans hts)⟩

lemma univ_locallyIntegrable (hf : HasCurvature f μ) : LocallyIntegrable f := by
  exact locallyIntegrableOn_univ.mp hf.locallyIntegrable

lemma congr (hf : HasCurvature f μ s) (hfg : AEOn f g s) : HasCurvature g μ s := by
  refine ⟨hf.isOpen, hf.locallyIntegrable.congr hfg, hf.finite, ?_⟩
  intro φ hφ hc hs
  rw [← hf.test φ hφ hc hs]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hf.isOpen.measurableSet).mp hfg] with z hz
  by_cases h : Δ φ z = 0
  · simp [h]
  · rw [hz (hs (tsupport_laplacian_subset φ (subset_tsupport _ h)))]

lemma zero (hs : IsOpen s) : HasCurvature 0 0 s := by
  refine ⟨hs, ?_, .zero, ?_⟩
  · exact locallyIntegrableOn_zero
  · simp

lemma add (hf : HasCurvature f μ s) (hg : HasCurvature g ν s) :
    HasCurvature (f + g) (μ + ν) s := by
  refine ⟨hf.isOpen, hf.locallyIntegrable.add hg.locallyIntegrable,
    hf.finite.add hg.finite, ?_⟩
  intro φ hφ hc hs
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_test hf.locallyIntegrable hφ hc hs)
      (integrable_test hg.locallyIntegrable hφ hc hs),
    hf.test φ hφ hc hs, hg.test φ hφ hc hs,
    Mass.integral_add (hf.finite.integrable hφ.continuous hc hs)
      (hg.finite.integrable hφ.continuous hc hs), mul_add]

lemma neg (hf : HasCurvature f μ s) : HasCurvature (-f) (-μ) s := by
  refine ⟨hf.isOpen, hf.locallyIntegrable.neg, hf.finite.neg', ?_⟩
  intro φ hφ hc hs
  simp [integral_neg, hf.test φ hφ hc hs]

lemma sub (hf : HasCurvature f μ s) (hg : HasCurvature g ν s) :
    HasCurvature (f - g) (μ - ν) s := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma smul (hf : HasCurvature f μ s) (r : ℝ) : HasCurvature (r • f) (r • μ) s := by
  refine ⟨hf.isOpen, hf.locallyIntegrable.smul r, hf.finite.smul r, ?_⟩
  intro φ hφ hc hs
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    hf.test φ hφ hc hs, Mass.integral_smul]
  ring

lemma sum {ι : Type*} {I : Finset ι} {f : ι → ℂ → ℝ} {m : ι → Mass}
    (hs : IsOpen s) (h : ∀ i ∈ I, HasCurvature (f i) (m i) s) :
    HasCurvature (∑ i ∈ I, f i) (∑ i ∈ I, m i) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero hs
  | @insert i I hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.1.add (ih h.2)

end HasCurvature
end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
