module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.FetchAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Answering

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Scale

public theorem fetchAPI (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] :
    FetchAPI K := by
  exact answering

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
