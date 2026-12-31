module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rigging
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StageAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Silver
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Voyage

/-!
# World-scale stage illumination
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura

/-- Results available on input satisfying StageLights
(see ShineAPI for ambient assumptions). -/
structure Shines (A : Aura K) (R : Rates K) : Prop extends A.StageLights R where
  rig : Rigging
  silver : Envelope.Silver
  bright : A.fixed.Bright
  era : Pixel.EraAPI K
  voyage : Pixel.VoyageAPI K

/-- Assemble Shines, given the contributing results. -/
lemma StageLights.shines
    [ContactMarginal K] [PrimeDistribution K] [StageAPI]
    {R : Rates K} [R.Valid] {A : Aura K} (h : A.StageLights R)
    (rig : Rigging) (silver : Envelope.Silver)
    (era : Pixel.EraAPI K) (voyage : Pixel.VoyageAPI K) :
    A.Shines R :=
  ⟨h, rig, silver, StageAPI.bright h.fixture.decorated, era, voyage⟩

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
