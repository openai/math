module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodAccess

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

/-- Tensor compatibility of slope measures for H arithmetic systems. -/
theorem tensorSlope_good (A : Arith) [Shifts A] [Good A] : TensorSlope A :=
  Good.slope A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
