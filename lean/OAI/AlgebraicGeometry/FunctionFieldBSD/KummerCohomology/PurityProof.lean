module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Purity
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Frobenius

/-!
# Purity via the seed Silver bridge
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


open OAI.NumberTheory.Transcendence.PeriodRelations

instance instPurity [CycleClass.EtaleOrientation] [FinitePlaces.EtaleRealization.WeakLefschetz]
    [FinitePlaces.EtaleRealization.Finiteness]
    [CycleClass.ScalarThm.{1,1}] [CycleClass.CycleThm.{1}] [CycleClass.FixedPointThm.{1}]
    [EffectivePlaces.Purity.Geometry] [EtExcision.{0}] : Purity where
  pure k _ _ _ p _ _ {_} _ hℓ := EffectivePlaces.Purity.et_purity p fun e => hℓ (e ▸ CharP.cast_eq_zero k p)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
