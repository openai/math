module

public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Remote
import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.VenueClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.Remote.Main

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

theorem completeClassification : CompleteClassification := by
  exact @complete_of_home classification Remote.home

end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions
