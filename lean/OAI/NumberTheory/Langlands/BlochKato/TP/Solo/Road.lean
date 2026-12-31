module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.March
public import OAI.NumberTheory.Langlands.LevelHeight
public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave

/-!
Site at an actual height tower.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open FundamentalCurve ED

def Road [Division] [PeriodRings] [LocalWDData] : Prop :=
  ∃ (_ : HaveContact) (_ : HavePrimeDistribution) (B : Base) (_ : B.Valid)
    (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) (_ : T.Valid),
    T.rates.Valid ∧ T.EdgeCosts T.rates ∧ March T.rates T.heightRep

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
