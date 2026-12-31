module

public import OAI.NumberTheory.Langlands.Degree.EnergyAPI
public import OAI.NumberTheory.Langlands.GridAPI
import OAI.NumberTheory.Langlands.Degree.EnergyGridSlope

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Closed

scoped instance energy : Degree.EnergyAPI := by
  exact ⟨fun D => D.energyFacts⟩

scoped instance grid : Degree.GridAPI := by
  exact {
    pf D := D.potentialFacts
    gf D h _ C := D.gradingFacts C h
    sf D := D.slopeFacts
    samples_point X := samples_close X
    regular_tilt D _ := D.regular_score
    slice_tilt D _ _ h hx hy X := D.slice_add_score X h hx hy
  }

end OAI.NumberTheory.Langlands.BlochKato.Section.Closed
