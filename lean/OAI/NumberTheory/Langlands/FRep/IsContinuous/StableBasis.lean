module

public import OAI.NumberTheory.Langlands.FRep.Continuous
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Existence of a stable basis

Given a basis of a continuous finite-dimensional representation of a compact
group over a normed field, we can change basis so that every matrix entry of
the representation has norm at most 1. Over a nonarchimedean field this means
the associated lattice is stable. Choose a tuple maximizing absolute determinant
among tuples from the orbits of the given basis vectors. This works even with
coefficients in a nondiscretely valued and/or incomplete field.
-/

public section

set_option autoImplicit false

open Module

namespace OAI.NumberTheory.Langlands.FRep

variable {K : Type} [NormedField K] {G : Type*} [Group G] [TopologicalSpace G]
  [CompactSpace G] {X : FRep K G}

theorem IsContinuous.exists_stable_basis (h : X.IsContinuous)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K X) :
    ∃ b' : Basis ι K X, ∀ g i j, ‖LinearMap.toMatrix b' b' (X.ρ g) i j‖ ≤ 1 := by
  let := moduleTopology K X
  have : IsModuleTopology K X := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd K X
  let S := ⋃ i, Set.range fun g ↦ X.ρ g (b i)
  have hc : IsCompact S := isCompact_iUnion fun i ↦ isCompact_range (h.orbit (b i))
  let T := {v : ι → X | ∀ i, v i ∈ S}
  have hb : ⇑b ∈ T := fun i ↦ Set.mem_iUnion.mpr ⟨i, 1, by simp⟩
  have hT : IsCompact T := isCompact_pi_infinite fun _ ↦ hc
  have cd : Continuous (fun v ↦ ‖b.det v‖) := by
    simp_rw [Basis.det_apply]
    refine (continuous_matrix ?_).matrix_det.norm
    exact fun i j ↦ (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp (continuous_apply j)
  obtain ⟨v, hv, hmax⟩ := hT.exists_isMaxOn ⟨_, hb⟩ cd.continuousOn
  have pos : 0 < ‖b.det v‖ :=
    lt_of_lt_of_le (show 0 < ‖b.det b‖ by rw [Basis.det_self, norm_one]; exact zero_lt_one) (hmax hb)
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.mpr (norm_pos_iff.mp pos).isUnit
  refine ⟨Basis.mk hli hsp.ge, fun g i j ↦ ?_⟩
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one, LinearMap.toMatrix_apply, Basis.coe_mk, ← norm_mul]
  change ‖(b.det v • (Basis.mk hli hsp.ge).coord i) (X.ρ g (v j))‖ ≤ _
  rw [Basis.det_smul_mk_coord_eq_det_update, MultilinearMap.toLinearMap_apply]
  apply hmax
  intro k
  by_cases hk : k = i
  · rw [hk, Function.update_self]
    obtain ⟨l, g', h'⟩ := Set.mem_iUnion.mp (hv j)
    exact Set.mem_iUnion.mpr ⟨l, g * g', by dsimp; rw [← h', map_mul, Module.End.mul_apply]⟩
  · rw [Function.update_of_ne hk]
    exact hv k

end OAI.NumberTheory.Langlands.FRep
