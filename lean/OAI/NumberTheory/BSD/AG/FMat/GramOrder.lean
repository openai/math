module

public import OAI.NumberTheory.BSD.AG.FMat.Gram
public import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.FMat.Spectral

/-!
# Positivity of Gram contraction

For the BSD rank proof.
-/

public section

namespace OAI.NumberTheory.BSD

open scoped ComplexOrder

variable {ι V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma gram_nonneg (v : ι → V) {A : FMat ι ι ℂ} (h : 0 ≤ A) : 0 ≤ gram v A := by
  obtain ⟨s, hs⟩ := A.exists_in
  obtain ⟨x, _, hx⟩ := (FMat.nonneg_iff.mp h).sum_outer hs
  rw [hx, map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [gram_outer_complex]
  positivity

lemma gram_mono (v : ι → V) : Monotone (gram v) := by
  intro A B h
  rw [← sub_nonneg, ← map_sub]
  exact gram_nonneg v (sub_nonneg.mpr h)

end OAI.NumberTheory.BSD
