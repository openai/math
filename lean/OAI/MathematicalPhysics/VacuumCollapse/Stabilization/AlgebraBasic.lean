module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Finite-dimensional spectra conventions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Complex eigenvalues, with algebraic multiplicity. -/
def eig (A : E →L[ℝ] E) : Multiset ℂ :=
  A.toLinearMap.charpoly.aroots ℂ

/-- All eigenvalues are in the open left half-plane. -/
def Hurwitz (A : E →L[ℝ] E) : Prop :=
  ∀ z ∈ eig A, z.re < 0

/-- Hyperbolic with `k` unstable eigenvalues, for a return. -/
def ReturnIndex (k : ℕ) (N : E →L[ℝ] E) : Prop :=
  (∀ z ∈ eig N, ‖z‖ ≠ 1) ∧
    ((eig N).filter (fun z => 1 < ‖z‖)).card = k

/-- Hyperbolic with `k` unstable eigenvalues, for a flow. -/
def FlowIndex (k : ℕ) (A : E →L[ℝ] E) : Prop :=
  (∀ z ∈ eig A, z.re ≠ 0) ∧
    ((eig A).filter (fun z => 0 < z.re)).card = k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
