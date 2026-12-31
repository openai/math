module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Maximal determinant basis

A continuously parametrized compact set spanning a finite-dimensional vector space over a
normed field contains a basis with respect to which its coordinates are all bounded by one.
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Langlands

open Module Set Submodule

theorem exists_basis_coord_norm_le_one {K V ι X : Type*}
    [NormedField K] [AddCommGroup V] [Module K V] [Finite ι]
    [TopologicalSpace X] [CompactSpace X] (e : Basis ι K V)
    (v : X → V) (hv : span K (range v) = ⊤)
    (hc : ∀ l : V →ₗ[K] K, Continuous (l ∘ v)) :
    ∃ (b : Basis ι K V) (s : ι → X), (∀ i, v (s i) = b i) ∧
      ∀ x i, ‖b.repr (v x) i‖ ≤ 1 := by
  classical
  let := Fintype.ofFinite ι
  let b' := Basis.ofSpan hv.ge
  let b := b'.reindex (b'.indexEquiv e)
  have (i : ι) : ∃ x, v x = b i := by
    apply Basis.ofSpan_subset hv.ge
    rw [show b i = _ from b'.reindex_apply (b'.indexEquiv e) i]
    exact mem_range_self _
  choose t ht using this
  have hd : Continuous fun s : ι → X ↦ e.det (v ∘ s) := by
    simp_rw [Basis.det_apply]
    exact (continuous_matrix fun i j ↦ (hc (e.coord i)).comp (continuous_apply j)).matrix_det
  obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMaxOn ⟨t, trivial⟩ hd.norm.continuousOn
  have hpos : 0 < ‖e.det (v ∘ s)‖ := lt_of_lt_of_le
    (by simpa only [show v ∘ t = b from funext ht] using norm_pos_iff.mpr (e.isUnit_det b).ne_zero)
    (hs (mem_univ t))
  obtain ⟨hi, hv'⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hpos))
  refine ⟨.mk hi hv'.ge, s, fun i ↦ ?_, fun x i ↦ ?_⟩
  · rw [Basis.coe_mk]
    rfl
  · have h : e.det (v ∘ s) * (Basis.mk hi hv'.ge).repr (v x) i =
        e.det (v ∘ Function.update s i x) := by
      rw [Function.comp_update]
      exact LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update hi hv'.ge i) (v x)
    rw [← mul_le_mul_iff_right₀ hpos, ← norm_mul, h, mul_one]
    exact hs (mem_univ _)

end OAI.LinearAlgebra.Langlands
