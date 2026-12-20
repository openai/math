module
public import OAI.NumberTheory.BSD.Central.Deck.Env

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck.Shop
open ShaFiniteness Stage

/-- The generic viewpoint of an old object. -/
abbrev look {G : PhaseGroup} {D : Deck G} {I : Type} (s : D.Shop I) :
    AddFun s.M s.B.G :=
  s.view.comp s.old

end OAI.NumberTheory.BSD.Deck.Shop
