module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.OrdGrid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage

/-! # The ordinary loom -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open Selection

@[instance_reducible]
def loom (o : OrdFrame) : Loom o.kit where
  proto := o.proto
  grid := o.grid
  rate := o.labScale.rate
  rate_part := o.rate_part

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
