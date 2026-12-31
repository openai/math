module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Total
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plans
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.HasDonors

/-! Facts at any HalfDay -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications
open scoped AG.Concrete Concrete

variable [Zenith] (t : HalfDay)

public theorem hasDonors : HasDonors t.g t.W.T.K := by
  exact t.g.hasDonors _

public theorem placement : PlacementAPI t.W.T := by
  infer_instance

public theorem total : Spiral.Total t.g t.W.P t.W.T := by
  apply spiral_total
  exact fun _ _ => Cyclic.runner _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
