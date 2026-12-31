module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.GleamChime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.Vicinal

/-!
# Near/local comparison packet
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Local Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

/-- Controlled two-leg proximity; projection and horizontal reach. -/
structure Lighthouse (S : Stage K)
    {G : ℕ → Globe} {C : Carillon S.spools (tack K) G} (L : Chimes C) : Prop where
  vicinal (p : ℕ) [Fact p.Prime] : (L.gleam p).Vicinal
  aglow (p : ℕ) [Fact p.Prime] : Aglow S (L.gleam p)

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
