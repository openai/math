module

public import OAI.NumberTheory.Langlands.GateBound
import OAI.NumberTheory.Langlands.GateBoundKit
import OAI.NumberTheory.Langlands.RotorKit

/-!
# Gate bound closure
-/

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

universe u v

public theorem haveThickValveAPI : ThickValveAPI.{u,v} := by
  exact @thickValveAPI semiRotorKit

end OAI.ArithmeticGeometry.Langlands
