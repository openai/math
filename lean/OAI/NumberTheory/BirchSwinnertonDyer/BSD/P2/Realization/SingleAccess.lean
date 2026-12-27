module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SingleCore
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Single

/-! Access the unary comparison via the rectangle identification. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public theorem singleTxn_eq (R : Realization) [R.World] (x : ℝ) :
    R.singleTxn x = R.soloTxn x := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
