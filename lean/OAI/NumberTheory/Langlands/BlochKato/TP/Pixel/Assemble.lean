module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Kit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.ContactMarginal
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.NumberTheory.Langlands.BlochKato.TP.Light.GhostProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.MissLaw
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.SealLaw
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Current
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.FleetlineProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.TaxProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.TowerProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.LaceCut

/-!
# Pixel: assembly around two packet constructors

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Light Set _root_.Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


theorem kit_of_packets (R : Rates K) [R.Valid] [ContactMarginal K] [PrimeDistribution K]
    (s : SplashAPI R) (c : ChorusAPI R) :
    Kit R := by
  let := sprayDone
  exact {
    mark := markAPI (missLaw K)
    packet := matchAPI (spotLaw K)
    ghost := ghostAPI (sealLaw R)
    era := eraAPI K
    step := stepAPI K
    receipt := receiptAPI R
    voyage := voyageAPI R
    focus := focusAPI K
    glyph := glyphAPI
    tax := taxAPI
    fleetline := fleetlineAPI K
    tower := towerAPI K
    splash := s
    chorus := c
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
