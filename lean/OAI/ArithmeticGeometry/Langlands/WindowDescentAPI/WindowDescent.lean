module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Common
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescendsWindows.Window

/-! Availability of descent for window cuts. -/

public section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

class WindowDescentAPI : Prop where
  common (B : Base) [B.Valid] : B.R.CommonSpectators
  descends (B : Base) [B.Valid] : B.R.DescendsWindows

end OAI.ArithmeticGeometry.Langlands
