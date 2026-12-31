module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Capacity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene.Backdrop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music

/-!
# Main internal goal: capacity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio

def CapacityGoal : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point} {p : ℕ} [Fact p.Prime] {F : Fabric E.R (Paint K)}
    (s : Scene p F), s.Backdrop → Music s → ∃ C, 0 < C ∧ s.Capacity C

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
