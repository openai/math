module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

/-!
# Characteristic of an algebraic extension of a finite field
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

lemma ff_prime (k : Type) [Field k] [FFAlg k] : (ringChar k).Prime := by
  obtain ⟨F, _, _, _, _⟩ := FFAlg.alg (k := k)
  have := (algebraMap F k).charP (algebraMap F k).injective (ringChar k)
  let := Fintype.ofFinite F
  obtain ⟨_,h,_⟩ := FiniteField.card (K := F) (p := ringChar k)
  exact h

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
