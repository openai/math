module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Harbor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Realized
public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Feasible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Fast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Compensates
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave

/-! # Intermediate assertion for the TP launch pad -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open FundamentalCurve Studio ED

/-- A valid tower whose rates both have feasible packets and allow
    spectral worlds for all marker chimes realized at height. -/
def Energized [Division] [TorsionData] : Prop :=
  ∃ (_ : HaveContact) (_ : HavePrimeDistribution) (B : Base) (_ : B.Valid)
    (T : Tower B) (_ : T.Valid),
    T.rates.Valid ∧
    (∃ P : Packets T.K, P.Feasible T.rates ∧ P.Fast ∧ P.Compensates) ∧
    ∀ {d} [Fintype d] (χ : Chime T.K d), χ.Realized T → χ.Sound → Harbor T.rates χ

end OAI.NumberTheory.Langlands.BlochKato.TP
