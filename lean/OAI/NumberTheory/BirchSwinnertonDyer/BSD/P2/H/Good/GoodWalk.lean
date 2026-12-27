module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodAccess

/-!
Small wrapper to access just Good.walk.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

public theorem Good.walk (A : Arith) [Shifts A] [Good A] : ChainComplete A := by
  exact (Good.impl A).walk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
