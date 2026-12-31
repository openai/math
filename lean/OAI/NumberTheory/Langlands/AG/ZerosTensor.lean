module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Zeros of tensor products
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open scoped TensorProduct
open Space

lemma tmul_eq_zero_field (K : Type*) [Field K]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    (x : M) (y : N) :
    x ⊗ₜ[K] y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hx => ?_
    obtain ⟨t,ht⟩ := Module.Projective.exists_dual_ne_zero K hx
    have := congrArg (TensorProduct.lid K N) (congrArg (t.rTensor N) h)
    simpa [smul_eq_zero, ht] using this
  · rintro (rfl | rfl) <;> simp

lemma QC.Sec.zeroSet_tensor {k : Type} [CommRing k] {X : Space k}
    {M N : QC X} (s : M.Sec) (t : N.Sec) :
    (s.tensor t).zeroSet = s.zeroSet ∪ t.zeroSet := by
  ext x
  induction x using Pt.inductionField with
  | point K x =>
    rw [zeroSet_field, Set.mem_union, zeroSet_field, zeroSet_field, eval_tensor]
    exact tmul_eq_zero_field K _ _

end OAI.NumberTheory.Langlands.AG
