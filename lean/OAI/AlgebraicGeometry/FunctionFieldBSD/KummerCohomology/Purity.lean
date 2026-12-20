module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Weights
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Etale

/-!
# Purity input for Weil and H¹
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

class Purity : Prop where
  pure (k : Type) [Field k] [IsAlgClosed k] [FFAlg k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    (etaleQ k ℓ).PureFrob p

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
