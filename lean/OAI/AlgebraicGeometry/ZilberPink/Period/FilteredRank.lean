module

public import OAI.AlgebraicGeometry.ZilberPink.Period.LieAlgebra
public import OAI.AlgebraicGeometry.ZilberPink.Period.Exponentiation
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Filtered rank of a vector orbit

Subtracts orbit ranks via graded-map strictness.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups Matrix

open Module

section Linear

variable {V W X : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ V]
    (p : V →ₗ[ℂ] W) (q : V →ₗ[ℂ] X) (U : Submodule ℂ V)

lemma ranks_subtract (h : U ⊓ p.ker ≤ q.ker) :
    finrank ℂ (U.map q) + finrank ℂ ((U ⊓ q.ker).map p) = finrank ℂ (U.map p) := by
  have a := p.finrank_map_add_finrank_inf_ker U
  have b := q.finrank_map_add_finrank_inf_ker U
  have c := p.finrank_map_add_finrank_inf_ker (U ⊓ q.ker)
  have e : (U ⊓ q.ker) ⊓ p.ker = U ⊓ p.ker := by
    rw [inf_right_comm, inf_eq_left.mpr h]
  rw [e] at c
  omega

lemma ranks_release (L : Submodule ℂ V) (hl : L ≤ U) (h : q.ker = L ⊔ p.ker) :
    finrank ℂ (U.map q) + finrank ℂ (L.map p) = finrank ℂ (U.map p) := by
  have a : p.ker ≤ q.ker := h ▸ le_sup_right
  have e : L.map p = (U ⊓ q.ker).map p := by
    rw [h, ← Submodule.comap_map_eq]
    apply le_antisymm
    · exact Submodule.map_mono (le_inf hl (Submodule.le_comap_map ..))
    · exact Submodule.map_le_iff_le_comap.mpr inf_le_right

  rw [e]
  exact ranks_subtract p q U (inf_le_right.trans a)

end Linear

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Infinitesimal motion of a vector under the group. -/
@[expose] def launch (e : TensorExpr) (v : e.idx n → ℂ) :
    Matrix n n ℂ →ₗ[ℂ] (e.idx n → ℂ) where
  toFun A := lieAction e A *ᵥ v
  map_add' A B := by rw [lieAction_add, add_mulVec]
  map_smul' z A := by rw [lieAction_smul, smul_mulVec]; rfl

variable {M : MHS n} {e : TensorExpr} {v : e.idx n → ℂ}

lemma launch_strict (h : ∀ t, (e.eval (M.action t)).val *ᵥ v = v) :
    ((M.eval e).F 0).comap (launch e v) = (launch e v).ker ⊔ parabolic M.F := by
  let A := M.dual.tens M
  let B := M.eval e
  let f := (launch e v).comp vectorize.symm.toLinearMap

  have eq t y : f ((A.action t).val *ᵥ y) = (B.action t).val *ᵥ f y := by
    obtain ⟨X, rfl⟩ := vectorize.surjective y
    change f ((A.action t).val *ᵥ X.vec) = _
    rw [MHS.tens_action, MHS.dual_action, glTens_dual_vec, MHS.eval_action]
    change lieAction e ((M.action t).val * X * ((M.action t)⁻¹).val) *ᵥ v = _ *ᵥ (lieAction e X *ᵥ v)
    rw [lieAction_conj, ← mulVec_mulVec, show ((e.eval (M.action t))⁻¹).val *ᵥ v = v by
      conv_lhs => rw [← h t]
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec], ← mulVec_mulVec]
  have graded i : (A.piece i).map f ≤ B.piece i := by
    rintro _ ⟨y, hy, rfl⟩
    exact B.mem_piece.mpr fun t => by rw [← eq, A.mem_piece.mp hy t, map_smul]
  have e1 : (B.F 0).comap f = f.ker ⊔ A.F 0 := by
    rw [MHS.F_eq, MHS.F_eq]
    exact A.internal.comap_part B.internal graded _
  have e2 : (A.F 0).comap vectorize.toLinearMap = parabolic M.F :=
    (Submodule.ext (parabolic_iff M)).symm
  change ((B.F 0).comap f).comap vectorize.toLinearMap = _
  rw [e1, ← e2]
  exact map_sup (Submodule.orderIsoMapComap vectorize).symm _ _

theorem rank_release {G H : Subgroup (GL n ℂ)} (h : G ≤ H)
    (hz : ZClosed (SetLike.coe G)) (hg : ∀ g, g ∈ G ↔ (e.eval g).val *ᵥ v = v)
    (hm : M.mt ≤ G) :
    finrank ℂ (((tangent H).map (launch e v)).map ((M.eval e).F 0).mkQ) +
      orbitRank (tangent G) M.F = orbitRank (tangent H) M.F := by
  have k : (launch e v).ker = tangent G :=
    (Submodule.ext (stabilizer_tangent hz hg)).symm
  rw [← Submodule.map_comp]
  apply ranks_release _ _ _ _ (lieOf_mono h)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.ker_mkQ, launch_strict, k]
  exact fun t => (hg _).mp (hm (M.action_mem_mt t))

end OAI.AlgebraicGeometry.ZilberPink.Period
