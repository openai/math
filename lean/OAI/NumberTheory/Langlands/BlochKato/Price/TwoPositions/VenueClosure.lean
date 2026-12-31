module

public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.RealizerClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Assemble

/-! # Two-position classification theorems -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

theorem classification : Classification := by
  exact @classify venueRealizer

-- Conditional on phase theory
theorem commonExtensions_of [PhaseAPI] : CommonExtensions := by
  exact @extensions venueRealizer _ realization

end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions
