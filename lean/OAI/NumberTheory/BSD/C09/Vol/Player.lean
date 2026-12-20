module

public import OAI.NumberTheory.BSD.Central.Deck.Core
public import OAI.NumberTheory.BSD.C09.Vol.Numerics
public import OAI.NumberTheory.BSD.C09.Mask.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09

/-- An upgraded normalized kernel over a deck, and its numerical model. -/
structure Player {G : PhaseGroup} (D : Deck G) where
  T : Kernel D.A G
  M : Tickets T
  N : Numerics

end OAI.NumberTheory.BSD.C09
