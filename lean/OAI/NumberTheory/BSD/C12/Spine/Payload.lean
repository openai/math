module

public import OAI.NumberTheory.BSD.Central.Deck.Rotation
public import OAI.NumberTheory.BSD.C07.Payload.Defs

/-!
# Deck of payload

Use scalar action of the arithmetic system, place at infinity.
Rotation from payload.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Payload

open RankCircuits.EC

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup} (p : Payload S E G)

/-- Deck of payload, using the infinite place. -/
@[implicit_reducible]
def deck (h : p.r.IsLawful) : Deck G :=
  p.r.deck S.k (S.rat none) (S.n_rat none) h

end OAI.NumberTheory.BSD.C07.Payload
