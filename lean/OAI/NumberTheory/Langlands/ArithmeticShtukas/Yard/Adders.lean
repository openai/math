module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Mess

/-!
# Adder syntax compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

omit [Wires.ExtensionKit] in
/-- No restriction on representatives. -/
@[instance_reducible]
def whiteInk {b : Bench} {r : Graded b.N PIT.Grade} (c : Coat r) : c.Ink b.A where
  ok _ := True
  zero := trivial
  add _ _ := trivial
  neg _ := trivial
  seq _ _ := trivial
  wr _ _ := trivial
  id _ := trivial
  runit _ := trivial
  runit_inv _ := trivial
  lunit _ := trivial
  lunit_inv _ := trivial
  braid _ _ := trivial
  braid_inv _ _ := trivial
  assoc _ _ _ := trivial
  assoc_inv _ _ _ := trivial
  unit := trivial
  unit_inv := trivial
  mul _ := trivial

/-- Adder for actual cabin coefficient plates, independent of the rest of a fleet. -/
@[instance_reducible]
def whiteAdder (A : Cloud) [QLinear A.C]
    {r : Graded A.armor.B.N PIT.Grade} (c : Coat r) :
    (whiteInk c).Adder where
  sum _ X := A.armorInner.incl.toAF.mapBipro (biproData (C := A.N) X)
  incl _ _ _ := trivial
  proj _ _ _ := trivial

namespace Fleet

variable (q : Fleet) (w : Height)

abbrev adderA (i : q.I) := whiteAdder q.a (q.CA i)

@[instance_reducible]
def adderD : (q.ink w).Adder where
  sum _ := q.stack
  incl _ X j := ((q.link ((q.stack₀ X).incl j)).seesD w).ok
  proj _ X j := ((q.link ((q.stack₀ X).proj j)).seesD w).ok

lemma tableD_eq (a : q.PP) :
    q.tableD w a = (q.adderD w).packet (q.D.eye w) a := rfl

lemma tableA_eq (a : q.PP) (i) :
    q.tableA w a i = (q.adderA i).packet (q.A.eye w) (q.pA a i) := rfl

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
