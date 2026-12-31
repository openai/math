module

public import OAI.NumberTheory.Langlands.Base.Refuge

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

public theorem haveRefuge : HaveRefuge := by
  exact @HaveRefuge.of_limits LimitsAPI.proved DiagonalAPI.proved

public theorem haveHome : HaveHome := @HaveRefuge.home haveRefuge

end OAI.NumberTheory.Langlands.Base
