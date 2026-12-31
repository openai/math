module

public import OAI.NumberTheory.Langlands.PlacesRational

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

abbrev pSpot (p : ℕ) [Fact p.Prime] : FinPlace ℚ :=
  FinPlace.ratEquiv.symm ⟨p, Fact.out⟩

abbrev archSpot : Place ℚ := Place.infinite default

end OAI.NumberTheory.Langlands.BlochKato.TP
