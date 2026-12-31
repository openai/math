module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Inks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.High

/-!
# Candidate rectangular gauge
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Aura

variable (A : Aura K)

abbrev space := A.P.space A.b

variable {I : ℕ → Type}

abbrev cloudbank (f : ∀ n, I n → Paint K) :=
  Sheet.pan A.ink.X f

abbrev cloud (f : ∀ n, I n → Paint K) :=
  Sheet.coating (fun n => A.mist (mg n)) f

def veil (r : HR) : Grid.Gauge A.ink.system :=
  ⟨fun f => A.T.lobe (A.cloudbank f) (A.cloud f) r⟩

lemma sheet_of_rectDomain {f} (h : A.space.rectDomain I f) : Sheet A.P A.b f where
  finite := h.1.finite
  quarto := (h.2.and h.1.high).mono fun _ g i => ⟨g.1 i,g.2 i⟩
  qp := h.1.qp

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
