module

public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Bearing projection
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

variable {L M : Type*}
  [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]

/-- Pull a degree back along a rank *map*, without rescaling.
Our main use has scale 1. -/
def loadAlong (i : RankHom L M) (D : Degree M) : Degree L where
  toFun x := D (i x)
  bot := by rw [map_bot, D.bot]
  top_ne_bot := by rw [map_top]; exact D.top_ne_bot
  bounded := let ⟨_, h⟩ := D.bounded; ⟨_, fun _ => h _⟩
  supermod x y := by
    dsimp only
    rw [map_sup, map_inf]
    exact D.supermod _ _
  usc := by
    let := Ranked.metricSpace M
    let := Ranked.metricSpace L
    exact D.usc.comp i.continuous

/-- Projection for a rank-preserving embedding of ranked lattices:
slope filtration of the pulled-back pairing degree. -/
def bearing (i : RankHom L M) (F : Score M) : Score L :=
  (loadAlong i F.degree).hn

end OAI.ArithmeticGeometry.Langlands.Viaduct

