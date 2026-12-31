module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Flow
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Harvest

/-!
# Germination closure

Also gives the `Flowing` input for completion.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

theorem flowing : Flowing := by
  exact Sprout.harvest

theorem germination : Germination :=
  flowing.germination

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
