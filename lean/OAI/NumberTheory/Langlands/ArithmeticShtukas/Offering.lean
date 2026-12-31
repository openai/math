module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionStatement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Approved
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Premiere.Premiere

/-!
# Our construction of determinant triples

Parameters for the construction:
* A Zenith kit (shared context).
* A set `s` of eligible dates. Can thus impose any finite number of
  additional certifications known to hold eventually.

Every triple it makes is presented by an Offering.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications
open scoped AG.Concrete Concrete

variable [Zenith]

/-- Choices producing a triple. -/
structure Offering (t : HalfDay) where
  p : Townhall t.W.toAgora t.c
  b : Basic t.F t.g.n t.g.b
  e : Spiral t.g t.W.P t.W.T b
  r : Premiere t.W.street

def Offering.display {t} (o : Offering t) : Workshop.Display :=
  Workshop.display t.g t.W.T o.b (o.r.triple (o.e.estate t.W o.p))

def builtOn (s : Set HalfDay) : Set Workshop.Display :=
  {d | ∃ t ∈ s, ∃ o : Offering t, o.display = d}

/-- The determinant charge theorem statement for this construction. -/
def Keystone : Prop :=
  ∀ s, HalfDay.Approved s → DeterminantCharge (builtOn s)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
