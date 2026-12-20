module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Positive definiteness is open among Hermitian matrices

Finite size over `RCLike`. Also closedness of the semidefinite cone.
-/

public section
namespace Matrix

open Filter Topology
open scoped ComplexOrder

variable {n K : Type*} [Fintype n] [RCLike K]
  {A : Matrix n n K}

theorem PosDef.eventually (h : A.PosDef) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.PosDef := by
  let U := {p : Matrix n n K × (n → K) | 0 < RCLike.re (star p.2 ⬝ᵥ (p.1 *ᵥ p.2))}
  have ho : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hi : ({A} : Set _) ×ˢ Metric.sphere 0 1 ⊆ U := by
    rintro ⟨_, x⟩ ⟨rfl : _ = _, hx⟩
    have hn : x ≠ 0 := fun e => by simp [e] at hx
    exact (RCLike.pos_iff.mp (h.dotProduct_mulVec_pos hn)).1
  obtain ⟨u, v, hu, _, ha, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere ..) ho hi
  filter_upwards [hu.mem_nhds (ha (Set.mem_singleton _))] with B hb
  intro hh
  refine PosDef.of_dotProduct_mulVec_pos hh ?_
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ v := hv (by simp [y, norm_smul, hn.ne'])
  have hp : 0 < star y ⬝ᵥ (B *ᵥ y) := RCLike.pos_iff.mpr
    ⟨huv (a := (B,y)) ⟨hb, hy⟩, hh.im_star_dotProduct_mulVec_self y⟩
  rw [show x = ‖x‖ • y from (smul_inv_smul₀ hn.ne' x).symm,
    star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact smul_pos hn (smul_pos hn hp)

theorem isClosed_posSemidef : IsClosed {A : Matrix n n K | A.PosSemidef} := by
  simp_rw [posSemidef_iff_dotProduct_mulVec, IsHermitian, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop))

end Matrix
