module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Doors
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications
open scoped AG.Concrete Concrete
variable [Zenith]

/-- The law holds at each estate we consider on this date. -/
def HalfDay.Each (t : HalfDay) (P : Estate t.W.street → Prop) : Prop :=
  ∀ (p : Townhall t.W.toAgora t.c)
    (b : Basic t.F t.g.n t.g.b)
    (e : Spiral t.g t.W.P t.W.T b),
    P (e.estate t.W p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
