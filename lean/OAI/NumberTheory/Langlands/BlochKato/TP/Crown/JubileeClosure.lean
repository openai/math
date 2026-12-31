module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Jubilee
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.JubileeProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.RoyalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.ManifestClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.LibraryClosure

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

public theorem jubilee {K : Type}
    [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] : JubileeAPI R := by
  have w := treasury R
  have := w.palette
  have := w.forest
  have := REC.libraryAPI K
  have mfest : FIN.ManifestAPI K := FIN.manifestAPI w.frost w.troupe.pixel.receipt
  exact @celebrate epochIndex epoch K _ _ _ _ _ _ _ _ R _ _ w.certified mfest

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
