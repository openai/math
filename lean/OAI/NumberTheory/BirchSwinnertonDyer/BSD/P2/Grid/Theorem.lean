module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OpsAssembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Finish

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open Ops

public theorem fullGrid {K : Type} [Fintype K] {pens : K → Pencil} {table : PairTable}
    [∀ k, (pens k).IsArith] (full : ∀ k, (pens k).IsFull)
    (has : Assembly.{0,1} pens table) :
    FullGrid pens table := by
  exact finish full has

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
