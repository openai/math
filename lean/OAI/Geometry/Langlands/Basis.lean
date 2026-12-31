module

import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# A maximal-determinant lattice basis

Generalizing the argument in `OAI.NumberTheory.Langlands.FRep.IsContinuous.StableBasis`.
-/

public section

open Module Set
open scoped Topology

namespace OAI.Geometry.Langlands

variable {K : Type*} [NormedField K] {X : Type*} [AddCommGroup X] [Module K X]
  [TopologicalSpace X] [IsModuleTopology K X] {ι : Type*} [Finite ι]

/-- A basis from within a compact spanning set such that every member has
coordinates bounded by one. -/
theorem compact_maximal_basis (b₀ : Basis ι K X)
    {s : Set X} (hc : IsCompact s) (hs : Submodule.span K s = ⊤) :
    ∃ b : Basis ι K X, (∀ i, b i ∈ s) ∧ ∀ x ∈ s, ∀ i, ‖b.repr x i‖ ≤ 1 := by
  classical
  let := Fintype.ofFinite ι
  let T := {v : ι → X | ∀ i, v i ∈ s}
  have hT : IsCompact T := isCompact_pi_infinite fun _ ↦ hc
  obtain ⟨b, hb⟩ : ∃ b : Basis ι K X, ⇑b ∈ T := by
    obtain ⟨u, hus, hsp, hi⟩ := exists_linearIndependent K s
    let b := Basis.mk hi (by rw [Subtype.range_coe, hsp, hs])
    refine ⟨b.reindex (b.indexEquiv b₀), fun i => ?_⟩
    rw [Basis.reindex_apply]
    unfold b; rw [Basis.coe_mk]; exact hus (Subtype.prop _)
  have cd : Continuous (fun v ↦ ‖b.det v‖) := by
    simp_rw [Basis.det_apply]
    refine (continuous_matrix ?_).matrix_det.norm
    exact fun i j ↦ (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp
      (continuous_apply j)
  obtain ⟨v, hv, hmax⟩ := hT.exists_isMaxOn ⟨_, hb⟩ cd.continuousOn
  have pos : 0 < ‖b.det v‖ :=
    lt_of_lt_of_le (show 0 < ‖b.det b‖ by rw [Basis.det_self, norm_one]; exact one_pos) (hmax hb)
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.mpr (norm_pos_iff.mp pos).isUnit
  refine ⟨Basis.mk hli hsp.ge, by rw [Basis.coe_mk]; exact hv, fun x hx i ↦ ?_⟩
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one, ← norm_mul]
  change ‖(b.det v • (Basis.mk hli hsp.ge).coord i) x‖ ≤ _
  rw [Basis.det_smul_mk_coord_eq_det_update, MultilinearMap.toLinearMap_apply]
  apply hmax
  intro j
  obtain rfl | h := eq_or_ne j i
  · rwa [Function.update_self]
  rw [Function.update_of_ne h]
  exact hv j

section
variable (K : Type*) [NontriviallyNormedField K] {X : Type*} [AddCommGroup X] [Module K X]
  [TopologicalSpace X] [ContinuousSMul K X]

theorem span_eq_top_of_mem_nhds_zero {s : Set X} (hs : s ∈ 𝓝 (0 : X)) :
    Submodule.span K s = ⊤ := by
  refine top_unique fun x _ => ?_
  have : Filter.Tendsto (fun a : K => a • x) (𝓝[≠] 0) (𝓝 0) := by
    rw [← zero_smul K x]
    exact (continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨a, hx, ha⟩ := ((this.eventually hs).and self_mem_nhdsWithin).exists
  rw [← inv_smul_smul₀ (show a ≠ 0 from ha) x]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

end
end OAI.Geometry.Langlands
