module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Positive distributions are measures
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Filter TopologicalSpace
open scoped Distributions ComplexOrder ContDiff

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

lemma test_compact_support (f : 𝓓(Ω, F)) : HasCompactSupport (fun x : Ω => f x) := by
  have h : IsCompact ((Subtype.val : Ω → E) ⁻¹' tsupport f) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact f.hasCompactSupport
    · rw [Subtype.range_val]
      exact f.tsupport_subset
  exact h.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset_preimage f continuous_subtype_val)

lemma test_outside (f : 𝓓(Ω, F)) {x : E} (hx : x ∉ Ω) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h ↦ hx (f.tsupport_subset h))

variable [FiniteDimensional ℝ E]

lemma exists_test_one {K : Set E} (hK : IsCompact K) (h : K ⊆ Ω) :
    ∃ f : 𝓓(Ω, ℝ), (∀ᶠ x in 𝓝ˢ K, f x = 1) ∧ ∀ x, f x ∈ Set.Icc 0 1 := by
  obtain ⟨L, hL, i, j⟩ := exists_compact_between hK Ω.isOpen h
  obtain ⟨f, hf, hf', hf''⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E) (n := ⊤) hK.isClosed i
  have hs : tsupport f ⊆ L :=
    closure_minimal (Function.support_subset_iff'.mpr hf') hL.isClosed
  exact ⟨⟨f, contMDiff_iff_contDiff.mp f.contMDiff,
    hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans j⟩, hf, hf''⟩

omit [NormedSpace ℝ F] in
lemma exists_test_norm_le {f : Ω → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ g : 𝓓(Ω, ℝ), ∀ x : Ω, ‖f x‖ ≤ g x := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨g, hg, hg'⟩ := exists_test_one (Ω := Ω)
    (hc.image continuous_subtype_val) (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  refine ⟨|C| • g, fun x ↦ ?_⟩
  change _ ≤ |C| * g x
  by_cases hx : x ∈ tsupport f
  · have h : g x = 1 := subset_of_mem_nhdsSet hg ⟨x, hx, rfl⟩
    rw [h, mul_one]
    exact (hC x).trans (le_abs_self _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact mul_nonneg (abs_nonneg _) (hg' x).1

lemma exists_test_norm_le_test (f : 𝓓(Ω, F)) :
    ∃ g : 𝓓(Ω, ℝ), ∀ x : E, ‖f x‖ ≤ g x := by
  obtain ⟨g, hg⟩ := exists_test_norm_le (f.continuous.comp continuous_subtype_val) (test_compact_support f)
  refine ⟨g, fun x ↦ ?_⟩
  by_cases hx : x ∈ Ω
  · exact hg ⟨x, hx⟩
  · simp [test_outside f hx, test_outside g hx]

variable [MeasurableSpace E] [BorelSpace E]
open scoped CompactlySupported

theorem measure_of_positive_real (T : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)
    (hp : ∀ f : 𝓓(Ω, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ T f) :
    ∃ μ : Measure Ω, IsLocallyFiniteMeasure μ ∧ ∀ f : 𝓓(Ω, ℝ), T f = ∫ x : Ω, f x ∂μ := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have : PosSMulMono ℝ C_c(Ω, ℝ) :=
    ⟨fun _ ha _ _ h x ↦ mul_le_mul_of_nonneg_left (h x) ha⟩
  let i : 𝓓(Ω, ℝ) →ₗ[ℝ] C_c(Ω, ℝ) :=
    ⟨⟨fun f ↦ ⟨⟨_, f.continuous.comp continuous_subtype_val⟩, test_compact_support f⟩,
      fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let e := LinearEquiv.ofInjective i (by
    intro f g h
    ext x
    by_cases hx : x ∈ Ω
    · exact DFunLike.congr_fun h ⟨x, hx⟩
    · rw [test_outside f hx, test_outside g hx])
  have hp' : ∀ x : i.range, 0 ≤ x.val → 0 ≤ T (e.symm x) := by
    intro x
    obtain ⟨f, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    intro hf
    refine hp f fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · exact hf ⟨x, hx⟩
    · exact le_of_eq (test_outside f hx).symm
  have hd : ∀ y : C_c(Ω, ℝ), ∃ x : i.range, 0 ≤ x.val + y := by
    intro y
    obtain ⟨g, hg⟩ := exists_test_norm_le y.continuous y.hasCompactSupport
    exact ⟨e g, fun x ↦ neg_le_iff_add_nonneg.mp ((neg_le_abs (y x)).trans (hg x))⟩
  obtain ⟨L, hL, hpos⟩ := riesz_extension (PointedCone.positive ℝ C_c(Ω, ℝ))
    ⟨_, T.comp e.symm.toLinearMap⟩ hp' hd
  let P : C_c(Ω, ℝ) →ₚ[ℝ] ℝ := ⟨L, fun x y h ↦ sub_nonneg.mp
    (L.map_sub y x ▸ hpos (y - x) (sub_nonneg.mpr h))⟩
  refine ⟨RealRMK.rieszMeasure P, inferInstance, fun f ↦ ?_⟩
  refine Eq.symm ((RealRMK.integral_rieszMeasure P (i f)).trans ((hL (e f)).trans ?_))
  exact congrArg T (e.symm_apply_apply f)

omit [FiniteDimensional ℝ E] in
lemma test_integrable (μ : Measure Ω) [IsLocallyFiniteMeasure μ] (f : 𝓓(Ω, F)) :
    Integrable (fun x : Ω => f x) μ :=
  (f.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (test_compact_support f)

open Complex

theorem measure_of_positive (T : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ)
    (hp : ∀ f : 𝓓(Ω, ℂ), (∀ x, 0 ≤ f x) → 0 ≤ T f) :
    ∃ μ : Measure Ω, IsLocallyFiniteMeasure μ ∧ ∀ f : 𝓓(Ω, ℂ), T f = ∫ x : Ω, f x ∂μ := by
  let i : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℂ) := TestFunction.postcompCLM ofRealCLM
  have hi (f : 𝓓(Ω, ℝ)) (x : E) : i f x = f x := by simp [i]
  have pos f (hf : ∀ x, 0 ≤ f x) : 0 ≤ T (i f) :=
    hp _ fun x ↦ by rw [hi]; exact ⟨hf x, rfl⟩
  obtain ⟨μ, hμ, h⟩ := measure_of_positive_real
    ((reCLM.toLinearMap.comp (T.restrictScalars ℝ)).comp i.toLinearMap)
    (fun f hf ↦ (pos f hf).1)
  have eq (f : 𝓓(Ω, ℝ)) : T (i f) = ∫ x : Ω, i f x ∂μ := by
    simp only [hi, integral_complex_ofReal]
    refine Complex.ext (h f) ?_
    obtain ⟨g, hg⟩ := exists_test_norm_le_test f
    have hp₁ := (pos g (fun x ↦ (norm_nonneg _).trans (hg x))).2
    have hp₂ := (pos (g - f) fun x ↦ sub_nonneg.mpr ((le_abs_self _).trans (hg x))).2
    rw [map_sub, map_sub, sub_im, ← hp₁] at hp₂
    simpa using hp₂
  refine ⟨μ, hμ, fun f ↦ ?_⟩
  obtain ⟨u, v, rfl⟩ : ∃ u v, f = i u + I • i v := by
    refine ⟨TestFunction.postcompCLM reCLM f, TestFunction.postcompCLM imCLM f, ?_⟩
    ext x
    simp [hi, mul_comm I]
  change _ = ∫ x : Ω, i u x + I • i v x ∂μ
  rw [map_add, map_smul, eq, eq, integral_add, integral_smul]
  · exact test_integrable _ _
  · exact (test_integrable μ (i v)).smul I

theorem measure_of_positive' (T : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ)
    (hp : ∀ f : 𝓓(Ω, ℂ), (∀ x, 0 ≤ f x) → 0 ≤ T f) :
    ∃ μ : Measure E, μ (Ω : Set E)ᶜ = 0 ∧
      (∀ K, IsCompact K → K ⊆ Ω → μ K < ⊤) ∧
      (∀ f : 𝓓(Ω, ℂ), Integrable f μ) ∧
      ∀ f : 𝓓(Ω, ℂ), T f = ∫ x, f x ∂μ := by
  obtain ⟨μ, hμ, he⟩ := measure_of_positive T hp
  refine ⟨μ.map Subtype.val, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe Ω.isOpen.measurableSet.compl]
    have : (Subtype.val : Ω → E) ⁻¹' (Ω : Set E) = Set.univ :=
      Set.eq_univ_of_forall (fun x ↦ x.property)
    simp [this]
  · intro K hK i
    rw [Measure.map_apply measurable_subtype_coe hK.measurableSet]
    refine IsCompact.measure_lt_top ?_
    rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact hK
    · rwa [Subtype.range_val]
  · intro f
    exact (integrable_map_measure f.continuous.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mpr (test_integrable μ f)
  · intro f
    exact (he f).trans (integral_map measurable_subtype_coe.aemeasurable
      f.continuous.aestronglyMeasurable).symm

theorem measure_of_positive_top (T : 𝓓((⊤ : Opens E), ℂ) →ₗ[ℂ] ℂ)
    (hp : ∀ f : 𝓓((⊤ : Opens E), ℂ), (∀ x, 0 ≤ f x) → 0 ≤ T f) :
    ∃ μ : Measure E, IsLocallyFiniteMeasure μ ∧ ∀ f : 𝓓((⊤ : Opens E), ℂ), T f = ∫ x, f x ∂μ := by
  obtain ⟨μ, -, h, -, e⟩ := measure_of_positive' T hp
  refine ⟨μ, ⟨fun x ↦ ?_⟩, e⟩
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  exact ⟨K, hx, h K hK (Set.subset_univ _)⟩

end OAI.Analysis.Langlands
