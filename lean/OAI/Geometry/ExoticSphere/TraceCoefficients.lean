import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import OAI.Geometry.ExoticSphere.TraceRigidity

/-!
Variables for the Laurent coefficients of handle traces are graded by their exponents.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace TraceRigidity.TraceCoefficients
open HahnSeries MvPolynomial
open Set

inductive Curve | x | y | commutator deriving DecidableEq

instance : Fintype Curve := ⟨{.x, .y, .commutator}, by intro s; cases s <;> simp⟩

abbrev HandleCurve := Handle × Curve

variable (k : Type*) [Field k] (A : ℕ)

abbrev Index := Handle × Coordinate × ℤ

def weight (i : Index) := i.2.2

abbrev Polynomials := MvPolynomial Index k
local notation "R" => Polynomials k
abbrev grades : ℤ→ Submodule k R := weightedHomogeneousSubmodule k weight
local instance : GradedRing (grades k) := weightedGradedAlgebra k weight

end TraceRigidity.TraceCoefficients

end

end OAI.Geometry.ExoticSphere
