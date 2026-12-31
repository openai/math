module

public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.VenueClosure

/-! # Common thermal extensions theorem -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

theorem commonExtensions : CommonExtensions := by
  exact @commonExtensions_of phaseAPI

end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions
