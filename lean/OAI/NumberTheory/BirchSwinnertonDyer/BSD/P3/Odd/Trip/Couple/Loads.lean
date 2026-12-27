module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Load
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.LoadProof

/-! Export from family rectangular sections to actual wires. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
open P2 Log

public theorem loads {α : Type} (R : Realization) [R.World] (r : Budget α) (q : α → Couple) :
    Load R r q := by
  exact Freight.packed R r q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
