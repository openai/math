module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Yard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Marker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Awake

/-!
# Leg out of the coefficients

For a marker use the given label on Y, carrying wires over via
the cached part of seed. In the special case of the unit payload,
the syntax is also available without a marker.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

variable {F G : Face}

abbrev Room.guide (a : Room K r) (y : a.bow.Y G (big r)) (V : a.br.Spool) :
    Luff a.bow G (big r) where
  v := y
  V := V
  μ := boost r * squeeze r

abbrev Room.hand (a : Room K r) (y : a.bow.Y G (big r)) :=
  a.guide y (tUnit _)

variable [Db.Law]

abbrev Arc.Crew.lead (wy : u.Crew G) (y : a.bow.Y G (big r)) :=
  (a.hand y).leg wy.top (Cover.unit g)

namespace Marker

variable (m : Marker a o g F G)

abbrev guide :=
  a.guide m.y m.v.src

abbrev L (wy : u.Crew G) :=
  m.guide.leg wy.top m.v.bill

end Marker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
