module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Realizer
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Realize
import OAI.NumberTheory.Langlands.BlochKato.Price.StableClosure

/-! # Realization theorems -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

theorem TwoPositions.realization : TwoPositions.Realization := by
  exact @TwoPositions.realize stabilization

theorem venueRealizer : VenueRealizer := by
  exact @TwoPositions.realizer stabilization

end OAI.NumberTheory.Langlands.BlochKato.Price
