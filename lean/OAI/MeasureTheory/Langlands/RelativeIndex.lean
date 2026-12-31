module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Finite relative index and invariant measure
-/

@[expose] public section

noncomputable section

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology


variable {G : Type*} [Group G] {H K : Subgroup G}

lemma relIndex_mul_measure [MeasurableSpace G] [MeasurableMul G]
    (hle : H ≤ K) (hH : MeasurableSet (H : Set G)) (hK : MeasurableSet (K : Set G))
    (hi : H.relIndex K ≠ 0) (μ : Measure G) [μ.IsMulLeftInvariant] :
    H.relIndex K * μ H = μ K := by
  have : (H.subgroupOf K).FiniteIndex := Subgroup.finiteIndex_iff.mpr hi
  have e : MeasurableEmbedding K.subtype := .subtype_coe hK
  have : MeasurableMul K :=
    ⟨fun x => ((measurable_const_mul x.val).comp measurable_subtype_coe).subtype_mk,
      fun x => ((measurable_mul_const x.val).comp measurable_subtype_coe).subtype_mk⟩
  have := Measure.IsMulLeftInvariant.comap μ e
  have he : K.subtype '' (H.subgroupOf K : Set K) = (H : Set G) :=
    Set.ext fun _ => ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
      fun hx => ⟨⟨_, hle hx⟩, hx, rfl⟩⟩
  have hu : K.subtype '' Set.univ = (K : Set G) := by ext; simp
  have h := MeasureTheory.Subgroup.index_mul_measure (H.subgroupOf K)
    (hH.preimage e.measurable) (μ.comap K.subtype)
  rw [e.comap_apply, e.comap_apply, he, hu] at h
  exact h

lemma relIndex_ne_zero_of_open [TopologicalSpace G] [IsTopologicalGroup G]
    (hH : IsOpen (H : Set G)) (hK : IsCompact (K : Set G)) : H.relIndex K ≠ 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : DiscreteTopology (K ⧸ H.subgroupOf K) :=
    QuotientGroup.discreteTopology (hH.preimage continuous_subtype_val)
  exact (Subgroup.finiteIndex_iff (H := H.subgroupOf K)).mp
    (Subgroup.finiteIndex_iff_finite_quotient.mpr (finite_of_compact_of_discrete))

end OAI.MeasureTheory.Langlands
