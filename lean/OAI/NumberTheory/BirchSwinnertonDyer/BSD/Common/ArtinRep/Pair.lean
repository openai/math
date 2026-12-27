module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Converse.Converse

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Mellin

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

open Modular
open scoped ComplexConjugate

/-- Weight-one Fricke transformation. -/
theorem pair (A : ArtinRep ℚ) (hd : A.dim = 2) (hc : A.character qbarConj = 0)
    (hi : A.invDim = 0) :
    Converse.Pair A.N A.a (fun n => conj (A.a n)) := by
  exact A.pairImpl hd hc hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep
