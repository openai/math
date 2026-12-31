module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.StepAPI.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Voyage

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.SetSail

/-!
# Rudder closure from pixel APIs

For the quantitative geometry part of the modified CX proof.
This assumes the indicated pixel hypotheses,
to be discharged elsewhere.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Pixel

theorem rudder {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    (era : EraAPI K) (step : StepAPI K) (voyage : VoyageAPI K) :
    PaletteAPI K ∧ HitchAPI K := by
  exact ⟨Rudder.palette (Rudder.sharp_pixel era) (Rudder.arc_pixel era step voyage),
    Rudder.attachment (Rudder.wind_pixel era)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
