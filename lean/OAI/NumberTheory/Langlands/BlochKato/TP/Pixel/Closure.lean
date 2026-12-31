module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Kit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.ContactMarginal
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Assemble
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.SplashProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ChorusProof

/-!
# Pixel: kit closure

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem kit (R : Rates K) [R.Valid] [ContactMarginal K] [PrimeDistribution K] :
    Kit R := by
  let := edgeGeometryDone
  exact kit_of_packets R (splash R) (chorus R)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
