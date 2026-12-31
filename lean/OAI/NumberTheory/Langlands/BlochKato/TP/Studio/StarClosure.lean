module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StarAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Config.Burn

/-!
# Star closure

Assumes three APIs to be
discharged elsewhere.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

theorem stellar {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [Fabric.ForestTheorem] [PaletteAPI K] (era : Pixel.EraAPI K) :
    StellarAPI K := by
  obtain ⟨_,_,hne⟩ := exists_pair_ne (Place ℚ)
  exact ⟨fun c => c.burn era hne⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
