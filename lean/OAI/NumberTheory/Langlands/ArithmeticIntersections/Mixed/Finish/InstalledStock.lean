module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.InstalledStock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Stock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.BoundTheaterClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryClosure
import OAI.NumberTheory.Langlands.OC.PrimeSectorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXClosurePool
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.OC.LocalClosure

/-!
# InstalledStock closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem installedStock [Arith.HaveSun] : InstalledStock := by
  have := Arith.haveGroupingKit
  have := weaver
  have := Meters.haveBoundTheater
  have := Measurements.Directed.ordinaryPricesAPI
  have := OC.havePrimeSector
  have := BX.inkAPI
  have := OC.localAPI
  exact installedStock_of

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
