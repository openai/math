module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Ghost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.StepAPI.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Voyage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Chorus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Splash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.FleetlineAPI.Fleetline
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Focus

/-!
# Pixel: all Pixel and Light APIs

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Kit (R : Rates K) : Prop where
  mark : MarkAPI R
  packet : MatchAPI R
  ghost : GhostAPI R
  era : EraAPI K
  step : StepAPI K
  receipt : ReceiptAPI K
  voyage : VoyageAPI K
  focus : FocusAPI K
  glyph : GlyphAPI K
  tax : TaxAPI K
  fleetline : FleetlineAPI K
  tower : TowerAPI K
  splash : SplashAPI R
  chorus : ChorusAPI R

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

