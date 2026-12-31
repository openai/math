module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.PartitionOfUnity

-- internal

/-!
# Smooth cutoffs for finite-dimensional spaces

Common variants of the smooth Urysohn lemma, specifying closed support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K U : Set E}

public theorem cutoff_closed (hK : IsClosed K) (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ U ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1) ∧ ∀ x, f x ∈ Icc 0 1 := /-impl-/ by
  obtain ⟨f, hz, ho, hr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ E) (n := ⊤) hU.isClosed_compl hK
    (disjoint_compl_left_iff_subset.mpr hs)
  refine ⟨f, f.contMDiff.contDiff, ?_, fun _ hx => ho.filter_mono (nhds_le_nhdsSet hx), hr⟩
  intro x hx
  by_contra h
  exact notMem_tsupport_iff_eventuallyEq.mpr
    (hz.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from h))) hx

public theorem cutoff_compact (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1) ∧ ∀ x, f x ∈ Icc 0 1 := /-impl-/ by
  obtain ⟨L, hL, hk, hl⟩ := exists_compact_between hK hU hs
  obtain ⟨f, hf, ht, he, hr⟩ := cutoff_closed hK.isClosed isOpen_interior hk
  have h := ht.trans interior_subset
  exact ⟨f, hf, hL.of_isClosed_subset (isClosed_tsupport _) h, h.trans hl, he, hr⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
