module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Rank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel

/-!
# Catalyst IPC hypotheses in shared panel scope
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}

/-- See `Dock.Berth`. -/
abbrev Nation (p : Panel K) {U P X : Hull E I K} (d : Dock U P X) : Prop :=
  d.Berth p.P p.b p.Use

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
