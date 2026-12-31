module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Interpolation from evaluations

Tool for Godement–Jacquet theory.
-/

public section

namespace OAI.LinearAlgebra.Langlands

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Recover all vectors by linear combinations of a fixed list of vectors,
using evaluations as coefficients. -/
lemma exists_interpolation [FiniteDimensional K V] (ev : ι → Dual K V)
    (h : ∀ v, (∀ i, ev i v = 0) → v = 0) :
    ∃ (n : ℕ) (a : Fin n → ι) (w : Fin n → V), ∀ v, ∑ j, ev (a j) v • w j = v := by
  classical
  have hs : ⊤ ≤ Submodule.span K (Set.range ev) := by
    have hbot : (Submodule.span K (Set.range ev)).dualCoannihilator = ⊥ := by
      refine le_bot_iff.mp (fun v hv => h v (fun i => ?_))
      exact (Submodule.mem_dualCoannihilator v).mp hv _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span K (Set.range ev)), hbot, Submodule.dualAnnihilator_bot]
  obtain ⟨n, b, hb⟩ : ∃ n, ∃ b : Basis (Fin n) K (Dual K V), ∀ j, ∃ i, ev i = b j := by
    let b := Basis.ofSpan hs
    refine ⟨_, b.reindex (b.indexEquiv (finBasis ..)), fun j => ?_⟩
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hs ⟨_, rfl⟩
  choose a ha using hb
  refine ⟨n, a, fun j => (evalEquiv K V).symm (b.dualBasis j), fun v => ?_⟩
  apply (evalEquiv K V).injective
  simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, ha]
  simpa using b.dualBasis.sum_repr (evalEquiv K V v)

lemma exists_interp_submodule (S : Submodule K V) [FiniteDimensional K S]
    (ev : ι → Dual K V) (h : ∀ v ∈ S, (∀ i, ev i v = 0) → v = 0) :
    ∃ (n : ℕ) (a : Fin n → ι) (w : Fin n → V), (∀ j, w j ∈ S) ∧
      ∀ v ∈ S, ∑ j, ev (a j) v • w j = v := by
  obtain ⟨n, a, w, hw⟩ := exists_interpolation (fun i => (ev i).comp S.subtype)
    (fun v hv => Subtype.ext (h v v.prop hv))
  refine ⟨n, a, fun j => w j, fun j => (w j).prop, fun v hv => ?_⟩
  simpa using congrArg S.subtype (hw ⟨v, hv⟩)

end OAI.LinearAlgebra.Langlands
