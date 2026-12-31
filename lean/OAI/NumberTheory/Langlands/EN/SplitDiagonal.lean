module

public import OAI.NumberTheory.Langlands.EntropySplit
public import OAI.NumberTheory.Langlands.EN.SwapDefs
import OAI.NumberTheory.Langlands.EN.Carries

/-!
# Duplication and splitting

Criterion using a swap test: the full regrouping identity for metric
projection can be tested on squares. Similarly, for split references,
the splitting of an equivariant minimizer can be tested by duplicating.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K}

/-- Split implies the swap symmetry contained in the test `SwapSplit`. -/
lemma IsSplit.push_swapFirst {x : State G (A.prod B)} (h : IsSplit x) :
    push (swapFirst A B) (x ⊗ₑ x) = x ⊗ₑ x := by
  obtain ⟨a,b,rfl⟩ := h
  exact ((Carries.swap a a).prod (.refl _)).transfer
    (carries (push_shuffle a b a b)).symm fun _ => rfl

/-- If both components of the grouped split projection are themselves
split, we have the expected identity for it. -/
lemma split_shuffle_of_split (x : State G (A.prod B)) (y : State G (C.prod D))
    (h : IsSplit (split (push (.shuffle A B C D) (x ⊗ₑ y))).1)
    (k : IsSplit (split (push (.shuffle A B C D) (x ⊗ₑ y))).2) :
    split (push (.shuffle A B C D) (x ⊗ₑ y)) =
      ((split x).1 ⊗ₑ (split y).1, (split x).2 ⊗ₑ (split y).2) := by
  obtain ⟨a,c,h⟩ := h
  obtain ⟨b,d,k⟩ := k
  refine split_eq_of_le _ _ _ ?_
  rw [splitProj, h, k, ← push_shuffle, ← push_shuffle a b c d, dist_push, dist_push]
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_tens_sq, dist_tens_sq]
  exact add_le_add (pow_le_pow_left₀ dist_nonneg (splitProj_min x a b) _)
    (pow_le_pow_left₀ dist_nonneg (splitProj_min y c d) _)

/-- Diagonal criterion for `Split`. -/
lemma split_of_diagonal (h : SwapSplit G)
    (hdiag : ∀ {A B : Lab K} (z : State G (A.prod B)),
      split (push (.shuffle A B A B) (z ⊗ₑ z)) =
        ((split z).1 ⊗ₑ (split z).1, (split z).2 ⊗ₑ (split z).2)) :
    Split G := by
  refine ⟨fun {A B C D} x y => ?_⟩
  let z := push (.shuffle A B C D) (x ⊗ₑ y)
  let zz := push (.shuffle ..) (z ⊗ₑ z)
  -- Swap the two copies of x.
  have he : push ((swapFirst A C).prod (swapFirst B D)) zz = zz := by
    have hc : Carries (.shuffle ..) (x ⊗ₑ y) z := rfl
    exact (carries (isSplit_tens x y).push_swapFirst).transfer
      ((hc.prod hc).trans (.of_push (.shuffle ..) _)) fun _ => rfl
  -- This symmetry descends to both components of split z.
  have H := congrArg split he
  unfold zz at H
  rw [split_push_prod, hdiag, Prod.mk.injEq] at H
  exact split_shuffle_of_split x y (h _ H.1) (h _ H.2)

/-- Duplication criterion for an equivariant map to preserve splitting. -/
lemma splitMap_of_diagonal (h : SwapSplit G)
    {ι : Type*} {X : ι → Geo K}
    (f : ∀ {A : Lab K}, (∀ i, State (X i) A) → State G A)
    (he : ∀ {A} (e : Gate A A) (z), f (fun i => push e (z i)) = push e (f z))
    (hdiag : ∀ {A} (z : ∀ i, State (X i) A), f (fun i => z i ⊗ₑ z i) = f z ⊗ₑ f z)
    (z : ∀ i, State (X i) (A.prod B)) (hz : ∀ i, IsSplit (z i)) :
    IsSplit (f z) := by
  apply h
  rw [← hdiag, ← he]
  exact congrArg f (funext fun i => (hz i).push_swapFirst)

end OAI.NumberTheory.Langlands.EN
