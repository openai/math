import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Countable
import OAI.Geometry.ExoticSphere.ClosedSkein
import OAI.Geometry.Skein.BallCoefficientAction

/-!
The Lee roots generate the coefficient field over the rationals.
-/

namespace OAI.Geometry.Skein.CoefficientAction

noncomputable section
open Function
open scoped ContDiff _root_.Topology _root_.Manifold ExoticSphere.Cap

open Skein
open ExoticSphere.ClosedSkein

def leeField := IntermediateField.adjoin ℚ (Set.range Lee.leeRoot)

end

end OAI.Geometry.Skein.CoefficientAction
