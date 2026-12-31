module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Hue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-!
# Worldscale input data
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (K) in
/-- Shared data for the pulse surrogates: the finite-stage rectangular systems,
their viewer binding, the smallness gauge, and choice of entropy-unit zoom. -/
structure Aura where
  D : Cadre K
  P : Packets K
  L : D.Binding P
  dye : D.Pigment
  T : Zoom D.E

namespace Aura

variable (A : Aura K)

/-- Vacuum width. -/
abbrev b := A.D.b

/-- Ground point. -/
abbrev E := A.D.E

/-- Zoomed point. -/
abbrev Z := A.T.target

/-- The fixed signed coefficient system. -/
abbrev fixed := A.L.fixed

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
