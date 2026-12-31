module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Keeper
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.CascadeClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Issue

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

variable {ep : Unit} [Epoch ep]

public theorem keeper {K : Type}
    [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] : Keeper R := by
  apply keeper_of_supply (Gait.gait R)
  intro D dye W ℓ S p _ J _ _ rot d pw ch sa pl B T U I bat
  exact ⟨Gait.service pw ch sa pl B T, Gait.flowing ch sa pl B T U bat⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
