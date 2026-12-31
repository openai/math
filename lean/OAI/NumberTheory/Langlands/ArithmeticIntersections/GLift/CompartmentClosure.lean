module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CompartmentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CompartmentProof
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.EN.JointClosure
import OAI.NumberTheory.Langlands.Arrows.AtlasPrismClosure
import OAI.Combinatorics.Langlands.FlagLayerClosure
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure

/-!
# Arithmetic compartment theorem: closure
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open Combinatorics.Langlands

public theorem compartmentAPI : CompartmentAPI := by
  let := LMS.jTheory.{0}
  let := EN.emJointTheorem
  let := Arrows.atlasPrismTheorem
  let := flagLayerTheorem.{0}
  exact compartmentAPI_of LMS.convolutionAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
