module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Label
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Heavy

/-!
# Booster labels

These have the strictest lag and enough burden to ensure that an edge
determines the root solution from the solution at y (see Assay).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open REC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

structure Desk.Boosts (d : Desk K) (y : ℕ) (l : Label K) : Prop where
  valid : l.Valid
  lag : l.lag = 0
  heavy : Heavy (d.width y + 1) l.e

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
