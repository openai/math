module

public import OAI.NumberTheory.Langlands.CompactURep
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Unitarity in a basis
-/

public section

namespace OAI.NumberTheory.Langlands

open Module Matrix

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace FRep

variable {X : FRep ℂ G}

open LinearMap (toMatrix)

private theorem unitary_of_fin {n : ℕ} (b : Basis (Fin n) ℂ X) (hc : X.IsContinuous)
    (h : ∀ g, toMatrix b b (X.ρ g⁻¹) = (toMatrix b b (X.ρ g))ᴴ) : X.UNITARY := by
  let r := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp X.ρ
  have hr (g) : r g ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
    have he : r g⁻¹ = star (r g) := h g
    constructor
    · rw [← he, ← map_mul, inv_mul_cancel, map_one]
    · rw [← he, ← map_mul, mul_inv_cancel, map_one]
  refine ⟨⟨n, r, hc.matrix b, hr⟩, ⟨.mk (b.equivFun.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm) fun g ↦ ?_⟩⟩
  apply LinearMap.ext
  intro x
  change WithLp.toLp 2 (b.equivFun (X.ρ g x)) =
    (toMatrix b b (X.ρ g)).toEuclideanLin (WithLp.toLp 2 (b.equivFun x))
  rw [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, Basis.equivFun_apply,
    Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]

theorem unitary_of_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ X)
    (hc : X.IsContinuous) (h : ∀ g, toMatrix b b (X.ρ g⁻¹) = (toMatrix b b (X.ρ g))ᴴ) :
    X.UNITARY := by
  let e := Fintype.equivFin ι
  refine unitary_of_fin (b.reindex e) hc fun g ↦ ?_
  ext i j
  simpa [LinearMap.toMatrix_apply, Basis.repr_reindex_apply] using
    congrArg (fun M ↦ M (e.symm i) (e.symm j)) (h g)

set_option backward.isDefEq.respectTransparency.types false in
theorem UNITARY.exists_basis (h : X.UNITARY) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℂ X),
      ∀ g, toMatrix b b (X.ρ g⁻¹) = (toMatrix b b (X.ρ g))ᴴ := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  let b := (EuclideanSpace.basisFun (Fin Y.dim) ℂ).toBasis
  let c := b.map e.toLinearEquiv.symm
  have hf (g) : toMatrix c c (X.ρ g) = Y.ρ g := by
    calc
      _ = toMatrix b b (e.toLinearEquiv.conj (X.ρ g)) := by
        ext i j
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        rfl
      _ = Y.ρ g := by
        rw [e.conj_apply_self]
        change toMatrix b b ((Y.ρ g).toEuclideanLin) = _
        rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  exact ⟨Y.dim, c, fun g => by rw [hf, hf, Y.ρ_inv]⟩

end FRep
end OAI.NumberTheory.Langlands
