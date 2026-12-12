module

public import OAI.Analysis.Nash.AlgebraicGerms
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.AlgebraicCard
import OAI.FieldTheory.AlgebraicClosure

/-!
# Algebraic closures of tuples

The relative algebraic closure of a complex tuple over ℚ is countable
when the index type is countable. Finite tuples admit algebraically
independent subtuples generating that closure, including relative to
an existing independent tuple.
-/

public section

namespace OAI.Analysis.Nash

open OAI.FieldTheory Set Function IntermediateField

variable {ι κ : Type*}

variable {x : ι → ℂ} {K : IntermediateField ℚ ℂ}

lemma apply_mem_aclQ (x : ι → ℂ) (i : ι) : x i ∈ aclQ x :=
  le_acl _ (subset_adjoin _ _ (mem_range_self _))

lemma aclQ_le_iff [IsAlgClosed K] : aclQ x ≤ K ↔ ∀ i, x i ∈ K := by
  rw [← acl_eq_self K, aclQ, acl_le_acl, adjoin_le_iff, range_subset_iff]
  rfl

lemma aclQ_le [IsAlgClosed K] (h : ∀ i, x i ∈ K) : aclQ x ≤ K :=
  aclQ_le_iff.mpr h

lemma aclQ_comp_le (x : ι → ℂ) (p : κ → ι) : aclQ (x ∘ p) ≤ aclQ x :=
  aclQ_le fun i => apply_mem_aclQ x (p i)

open Cardinal in
lemma countable_aclQ [Countable ι] (x : ι → ℂ) : Countable (aclQ x) := by
  have : Countable (adjoin ℚ (range x)) :=
    mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le _ _).trans
      (sup_le (sup_le mk_le_aleph0 (countable_range x).le_aleph0) le_rfl))
  have : (aclQ x : Set ℂ).Countable :=
    (Algebraic.countable (adjoin ℚ (range x)) ℂ).mono (fun _ => mem_acl.mp)
  exact this.to_subtype

lemma exists_subtuple_ai (x : ι → ℂ) :
    ∃ s : Set ι, AlgebraicIndependent ℚ (s.domRestrict x) ∧ aclQ (s.domRestrict x) = aclQ x :=
  exists_subtuple_basis ℚ x

lemma exists_subtuple_ai_fin [Finite ι] (x : ι → ℂ) :
    ∃ (n : ℕ) (p : Fin n → ι), Injective p ∧ AlgebraicIndependent ℚ (x ∘ p) ∧
      aclQ (x ∘ p) = aclQ x :=
  exists_subtuple_basis_fin ℚ x

lemma aclQ_sum (x : ι → ℂ) (y : κ → ℂ) :
    aclQ (Sum.elim x y) = (adjoin (adjoin ℚ (range x)) (range y)).acl.restrictScalars ℚ := by
  rw [aclQ, Set.Sum.elim_range, ← adjoin_adjoin_left]
  exact acl_restrictScalars _ _

lemma exists_subtuple_ai_sum [Finite κ] (hx : AlgebraicIndependent ℚ x) (y : κ → ℂ) :
    ∃ (n : ℕ) (p : Fin n → κ), Injective p ∧
      AlgebraicIndependent ℚ (Sum.elim x (y ∘ p)) ∧
      aclQ (Sum.elim x (y ∘ p)) = aclQ (Sum.elim x y) := by
  obtain ⟨n, p, hp, hi, he⟩ := exists_subtuple_basis_fin (adjoin ℚ (range x)) y
  refine ⟨n, p, hp, ai_sum_iff.mpr ⟨hx, hi⟩, ?_⟩
  rw [aclQ_sum, aclQ_sum, he]

end OAI.Analysis.Nash
