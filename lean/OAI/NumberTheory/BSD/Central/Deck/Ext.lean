module

public import OAI.NumberTheory.BSD.Central.Deck.Core
public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Place
public import OAI.NumberTheory.BSD.Central.Arith.MapLinear

/-!
# Extensions of decks

A strong extension respecting the other packaged data. Codes need
only persist forwards; new codes are possible.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup}

/-- A strong extension of decks. -/
structure Ext (D D' : Deck G) where
  F : AC.Strong D.A D'.A
  linear : F.Linear D.k D'.k
  place : F.PlaceLink D.v D'.v
  code {B C} (l : F.Link B C) {X} : D.Code B X → D'.Code C (l.fiber.cut X)
  tr {B C} (l : F.Link B C) {X} (hx : D.Code B X) (z) :
    D'.tr C (l.fiber.cut X) z = l.fiber.cut (D.tr B X z)

namespace Ext

variable {D D' : Deck G} (e : D.Ext D')
variable {B : D.A.Bundle} {C : D'.A.Bundle} (l : e.F.Link B C)
variable {X : B.Cut} {Y : C.Cut}

theorem code_of_rel (h : l.fiber.relCut X Y) (hx : D.Code B X) : D'.Code C Y :=
  (show l.fiber.cut X = Y from h) ▸ e.code l hx

theorem rel_tr (h : l.fiber.relCut X Y) (hx : D.Code B X) (z) :
    l.fiber.relCut (D.tr B X z) (D'.tr C Y z) := by
  rw [← show l.fiber.cut X = Y from h, e.tr l hx]
  rfl

end Ext

end OAI.NumberTheory.BSD.Deck
