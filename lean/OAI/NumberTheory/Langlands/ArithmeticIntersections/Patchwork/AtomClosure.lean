module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.AtomJoint
import OAI.NumberTheory.Langlands.Jensen.PrimitiveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.HelpersProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.BillClosure

/-! # Closure: Jensen for camera atoms -/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

theorem atomAPI : AtomAPI := by
  have := Jensen.primitiveWorks.{0,0}
  have := Measurements.Literal.helpers
  have := Measurements.Template.billInterpolation
  exact mkAtomAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
