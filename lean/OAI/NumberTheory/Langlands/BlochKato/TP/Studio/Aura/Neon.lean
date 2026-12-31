module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Veil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Dust

/-!
# Panel and dust
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


namespace Aura

variable (A : Aura K)

abbrev panel : Panel K := ⟨A.P, A.b⟩

lemma panel_ok : A.panel.OK := A.D.pos

abbrev dust (I : ℕ → Type) : Dust (A.ink.F I) :=
  A.ink.dust I A.veil

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
