module

public import OAI.NumberTheory.Langlands.BF.BFBound
public import OAI.NumberTheory.Langlands.SerreFractions

/-!
# Bounded arrows as fractions
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BF

open scoped Ac

variable {C : Ac} [Abel C] [Tau C]

/-- Denominator for bounded arrows: a central parameter. -/
inductive Denom : {A B : FB C} → Mor A B → Prop
  | base (t : ℝ) (A : FB C) : Denom (tau t A)

theorem loc (C : Ac) [Abel C] [Tau C] : (data C).RightFrac Denom where
  inverts := by
    intro X Y s h
    cases h
    change ((bd C).map _).IsIso
    rw [bd_tau]
    exact tau_isIso _ _
  roof := by
    intro A B g
    change Mor (bd C A) (bd C B) at g
    obtain ⟨t,ht,f,h⟩ := exists_bound_ge g 0
    rw [tauIso_hom ht, ← tau_nat] at h
    exact ⟨_,_,f, .base t A,h.symm⟩
  cancel := by
    intro A B f g h
    exact ⟨_,_, .base 0 A, by rw [bd_faithful h]⟩

end OAI.NumberTheory.Langlands.BF
