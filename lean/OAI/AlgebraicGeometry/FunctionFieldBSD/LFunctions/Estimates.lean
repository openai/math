module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

lemma norm_sum_card (S : Multiset ℂ) (R : ℝ)
    (h : ∀ x ∈ S, ‖x‖ ≤ R) : ‖S.sum‖ ≤ S.card * R := by
  have := Multiset.sum_map_le_sum_map _ (fun _ => R) h
  simpa using (norm_multiset_sum_le S).trans this

end OAI.AlgebraicGeometry.FunctionFieldBSD
