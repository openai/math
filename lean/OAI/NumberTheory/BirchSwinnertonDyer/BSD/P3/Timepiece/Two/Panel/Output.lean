module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Output

/-!
# Sharp blocks via the limit argument
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped Topology NNReal Cut

theorem Panel.sharpBlocks {p : Nat.Primes} {σ : Bench p} (P P' : Panel σ) : P.SharpBlocks P' := by
  exact L.result P P' (P.squeeze P')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
