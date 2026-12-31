module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Loom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard

/-! Vertical loom from packet laws -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type}
variable {B : Base} [Coherent B.R]

namespace Yard

variable {L} (Y : Yard B L) (e : ι ↪ ℕ) (a : Shape) (I : Box L) (w : ℝ)

def rack : Rack (Y.slot a I w).gen ι where
  ax i := Y.axis a I w (e i)
  cross _ _ n := Y.cross a I w (e.injective.ne n)

variable [ETape.StructureAPI] {I}

def loom (r : Tax I) : Loom (Y.slot a I w).gen ι where
  toRack := Y.rack e a I w
  base := Y.base a w r
  fit i := Y.fit a w (e i) r

end Yard
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
