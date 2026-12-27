module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Program


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}

noncomputable def X [Finite I] [LinearOrder I] (S : Sense R p I) (x : Wrd I) :
    Sh I (STw p I) (Obj S.P) := by
  exact (S.program x).X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
