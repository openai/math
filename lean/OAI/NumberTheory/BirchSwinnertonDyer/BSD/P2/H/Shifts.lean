module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BasicShifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodImpl

public section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

/--
The predicate standing for the extra properties of an arithmetic
system used in H applications.

When reading hypotheses mentioning this predicate, consult
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodAccess` and `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodImpl` to see its meaning.
-/
def GoodBase (A : Arith.{u}) [Shifts A] : Prop := by
  exact GoodImpl A

/-- The H predicate, as typeclass. See `GoodBase`. -/
class Good (A : Arith.{u}) [Shifts A] : Prop where
  base : GoodBase A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
