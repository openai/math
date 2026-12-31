module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.TotallyBounded

/-!
# Barycenter in a complete locally convex space via one injection
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands.Barycenter

open MeasureTheory Filter Topology

variable {E F G α : Type*} [AddCommGroup E] [Module ℝ E]
  [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [MeasurableSpace α]

lemma isCompact_closedConvexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (closedConvexHull ℝ s) := by
  rw [closedConvexHull_eq_closure_convexHull, isCompact_iff_totallyBounded_isComplete]
  exact ⟨(totallyBounded_convexHull.mpr hs.totallyBounded).closure, isClosed_closure.isComplete⟩

section
variable {μ : Measure α} [IsProbabilityMeasure μ]
  (L : E →L[ℝ] F) {f : α → E} {s : Set E}

lemma exists_average (hs : IsCompact s) (h : ∀ᵐ x ∂μ, f x ∈ s)
    (hf : Integrable (fun x => L (f x)) μ) :
    ∃ y ∈ closedConvexHull ℝ s, L y = ∫ x, L (f x) ∂μ :=
  (convex_closedConvexHull.linear_image L.toLinearMap).integral_mem
    ((isCompact_closedConvexHull hs).image L.continuous).isClosed
    (h.mono (fun x hx => ⟨f x, subset_closedConvexHull hx, rfl⟩)) hf

lemma average_mem (hL : Function.Injective L)
    (hs : IsCompact s) (h : ∀ᵐ x ∂μ, f x ∈ s) (hf : Integrable (fun x => L (f x)) μ)
    {y : E} (hy : L y = ∫ x, L (f x) ∂μ) :
    y ∈ closedConvexHull ℝ s := by
  obtain ⟨z, hz, he⟩ := exists_average L hs h hf
  rwa [hL (hy.trans he.symm)]

lemma average_eq (hL : Function.Injective L)
    (hs : IsCompact s) (h : ∀ᵐ x ∂μ, f x ∈ s) (hf : Integrable (fun x => L (f x)) μ)
    {y : E} (hy : L y = ∫ x, L (f x) ∂μ)
    (M : E →L[ℝ] G) (hg : Integrable (fun x => M (f x)) μ) :
    M y = ∫ x, M (f x) ∂μ := by
  obtain ⟨z, -, he⟩ := exists_average (L.prod M) hs h (hf.prodMk hg)
  change (L z, M z) = ∫ x, (L (f x), M (f x)) ∂μ at he
  rw [integral_pair hf hg, ← hy] at he
  rw [← hL (congr_arg Prod.fst he : L z = L y)]
  exact congr_arg Prod.snd he

end

variable [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]

lemma tendsto_average (L : E →L[ℝ] F) (hL : Function.Injective L)
    {ι : Type*} {l : Filter ι} {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ι → Set α} (hK : ∀ i, IsCompact (K i)) (h : ∀ i, ∀ᵐ x ∂μ i, x ∈ K i)
    {x : α} (hx : ∀ W ∈ 𝓝 x, ∀ᶠ i in l, K i ⊆ W)
    {f : α → E} (hf : Continuous f)
    {y : ι → E} (hy : ∀ i, L (y i) = ∫ a, L (f a) ∂μ i) :
    Tendsto y l (𝓝 (f x)) := by
  intro W hW
  obtain ⟨W', hW'm, hW'c, hsub⟩ := exists_mem_nhds_isClosed_subset hW
  obtain ⟨V, ⟨hVm,hVc⟩, hV⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) _).mem_iff.mp hW'm
  change ∀ᶠ i in l, y i ∈ W
  filter_upwards [hx _ ((hf.tendsto x) hVm)] with i hi
  have hi' : f '' (K i) ⊆ V := Set.image_subset_iff.mpr hi
  apply hsub
  apply closure_minimal hV hW'c
  apply closedConvexHull_min (hi'.trans subset_closure) hVc.closure isClosed_closure
  refine average_mem L hL ((hK i).image hf)
    ((h i).mono fun a ha => Set.mem_image_of_mem f ha) ?_ (hy i)
  rw [← Measure.restrict_eq_self_of_ae_mem (h i)]
  exact (L.continuous.comp hf).continuousOn.integrableOn_compact (hK i)

end OAI.Analysis.Langlands.Barycenter
