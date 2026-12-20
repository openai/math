module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

/-!
# Pointwise finite subfields
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces IntermediateField

public lemma ff_power (k : Type) [Field k] [FFAlg k] (x : k) :
    ∃ n : ℕ, 1 < n ∧ x ^ n = x := by
  obtain ⟨F,_,_,_,_⟩ := FFAlg.alg (k := k)
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) x)
  have : Finite F⟮x⟯ := Module.finite_of_finite F
  let := Fintype.ofFinite F⟮x⟯
  exact ⟨_, Fintype.one_lt_card, congrArg Subtype.val
    (FiniteField.pow_card (⟨x, mem_adjoin_simple_self F x⟩ : F⟮x⟯))⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
