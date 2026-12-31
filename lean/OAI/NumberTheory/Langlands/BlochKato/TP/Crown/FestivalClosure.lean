module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Festival
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.JubileeClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.RegaliaClosure

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

public theorem festival {K : Type}
    [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    [PeriodRings] (R : Rates K) [R.Valid] : FestivalAPI R := by
  exact hold regalia (jubilee R)

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
