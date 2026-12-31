module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Radius

/-!
# The scalar gauge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Cadre

variable (D : Cadre K)

abbrev scalar (m : ℕ) [NeZero m] := D.X (.of (ZMod m)) 0

def Oiled (P : ∀ (m : ℕ) [NeZero m], ℝ → Set (D.scalar m)) : Prop :=
  ∃ C, ∀ (m : ℕ) [NeZero m], Radius D.E m 1 C (P m)

end Cadre

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
