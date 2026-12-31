module

public import OAI.Analysis.Langlands.SchwartzComplete
public import OAI.Analysis.Langlands.TestSchwartz
import OAI.Analysis.Langlands.SchwartzDensity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Countability properties for Schwartz and test function spaces
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter TopologicalSpace
open scoped SchwartzMap Distributions

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

instance : (uniformity 𝓢(E, F)).IsCountablyGenerated :=
  IsUniformAddGroup.uniformity_countably_generated

variable [FiniteDimensional ℝ E] [SecondCountableTopology F]

open _root_.ContDiffMapSupportedIn

instance (i : ℕ) : SecondCountableTopology (E [×i]→L[ℝ] F) := by
  induction i with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).isometry.isEmbedding.isInducing.secondCountableTopology
  | succ i ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ _ F).isometry.isEmbedding.isInducing.secondCountableTopology

instance (K : Compacts E) (n : ℕ∞) : SecondCountableTopology 𝓓^{n}_{K}(E, F) := by
  let L (i : ℕ) := structureMapCLM (K := K) (F := F) ℝ n i
  let J (i : ℕ) (f : 𝓓^{n}_{K}(E, F)) : C(↥K, E [×i]→L[ℝ] F) :=
    ⟨_, (L i f).continuous.comp continuous_subtype_val⟩
  have hz i f x (hx : x ∉ K) : L i f x = 0 := by
    unfold L
    rw [structureMapCLM_apply]
    split
    · exact f.iteratedFDeriv_zero_on_compl hx
    · rfl
  have he i f g : dist (J i f) (J i g) = dist (L i f) (L i g) := by
    refine le_antisymm ((ContinuousMap.dist_le dist_nonneg).mpr fun x ↦
      (BoundedContinuousFunction.dist_le dist_nonneg).mp (le_refl (dist (L i f) (L i g))) x.val) ?_
    refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x ↦ ?_
    by_cases hx : x ∈ K
    · exact (ContinuousMap.dist_le dist_nonneg).mp
        (le_refl (dist (J i f) (J i g))) ⟨x,hx⟩
    · rw [hz _ _ _ hx, hz _ _ _ hx, dist_self]; exact dist_nonneg
  have hL : IsInducing (fun f i ↦ L i f) :=
    (isUniformEmbedding_pi_structureMapCLM ℝ).isEmbedding.isInducing
  refine IsInducing.secondCountableTopology (f := fun f i ↦ J i f)
    (isInducing_iff_nhds.mpr fun f ↦ ?_)
  rw [hL.nhds_eq_comap]
  apply eq_of_forall_le_iff
  intro l
  rw [← tendsto_iff_comap, ← tendsto_iff_comap, tendsto_pi_nhds, tendsto_pi_nhds]
  refine forall_congr' fun i ↦ ?_
  erw [Metric.tendsto_nhds, Metric.tendsto_nhds (u := J i)]
  simp only [he]

instance (Ω : Opens E) (n : ℕ∞) : SeparableSpace 𝓓^{n}(Ω, F) := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  let C (i : ℕ) : Compacts E := ⟨_, (K.isCompact i).image continuous_subtype_val⟩
  have hC i : (C i : Set E) ⊆ Ω := by rintro _ ⟨x, -, rfl⟩; exact x.property
  let L (i : ℕ) : 𝓓^{n}_{C i}(E, F) →L[ℝ] 𝓓^{n}(Ω, F) :=
    TestFunction.ofSupportedInCLM ℝ (hC i)
  let u (f : Σ i : ℕ, 𝓓^{n}_{C i}(E, F)) := L f.1 f.2
  have hu : Function.Surjective u := by
    intro f
    have hc : IsCompact ((Subtype.val : Ω → E) ⁻¹' tsupport f) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset]
      · exact f.hasCompactSupport
      · simpa using f.tsupport_subset
    obtain ⟨i, hi⟩ := K.exists_superset_of_isCompact hc
    exact ⟨⟨i, ⟨f, f.contDiff, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
      hx ⟨⟨x, f.tsupport_subset h⟩, hi h, rfl⟩⟩⟩, rfl⟩
  exact hu.denseRange.separableSpace (continuous_sigma_iff.mpr fun i ↦ (L i).continuous)

instance : SecondCountableTopology 𝓢(E, F) := by
  have : SeparableSpace 𝓢(E, F) :=
    TestFunction.denseRange_toSchwartzMap.separableSpace TestFunction.continuous_toSchwartzMap
  have : MetrizableSpace 𝓢(E, F) := UniformSpace.metrizableSpace
  infer_instance

end OAI.Analysis.Langlands
