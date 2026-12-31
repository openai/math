module

public import OAI.NumberTheory.Langlands.Base.RelayPaths
import OAI.NumberTheory.Langlands.BasePaths
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

public theorem ConstPathsAPI.proved : ConstPathsAPI := by
  exact @ConstPathsAPI.of_deps haveGroupingKit GoodModelAPI.proved

end OAI.NumberTheory.Langlands.Base
