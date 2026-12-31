module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkySwap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped

/-! # Common properties of skies in arithmetic Gaussian lifts -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

variable {K : LabelKit} {R : Arith}

/-- Geometry requirements for skies used in Gaussian lifts. Beyond
this, the ordinary realization of Definition realization:ordinary
will satisfy `Sky.Mirror`. -/
class Blue (N : Sky K R) : Prop extends N.Good, N.Swap, N.Grouped

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
