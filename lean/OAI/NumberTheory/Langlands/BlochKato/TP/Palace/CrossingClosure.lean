module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Crossing
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Channel

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

variable {ep : Unit} [Epoch ep]

public theorem crossing {K : Type}
    [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] : Crossing R := by
  exact channel (Gait.gait R)

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
