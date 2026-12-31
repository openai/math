module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Pointwise decay along wave chains

A classical formulation used for stability tests in our implementation of [V E2].
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

/-- Which boundary condition on a domain? -/
inductive Boundary
  /-- Outflow; restriction spaces -/
  | out
  /-- Inflow; supported spaces -/
  | supp
  deriving DecidableEq

/-- Closed cylinder. -/
def cyl (D : Set (X 3)) (t u : ℝ) : Set (X 4) :=
  {x | x 0 ∈ Icc t u ∧ x.tail ∈ D}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Classical solution of a homogeneous block. -/
structure ClassicalSol (P : (X 4 → E) → X 4 → E) (k : ℕ∞)
    (bc : Boundary) (D : Set (X 3)) (t u : ℝ) (h : X 4 → E) : Prop where
  reg : COn k h (cyl D t u)
  supported : bc = .supp → ∀ x ∈ cyl Dᶜ t u, h x = 0
  solves : ∀ x ∈ cyl D t u, P h x = 0

/-- Solutions on consecutive copies of the block with matching value and velocity. -/
structure ClassicalChain (P : (X 4 → E) → X 4 → E) (k : ℕ∞)
    (bc : Boundary) (D : Set (X 3)) (t u : ℝ) (h : ℕ → X 4 → E) : Prop where
  sol : ∀ n, ClassicalSol P k bc D t u (h n)
  seam : ∀ n, ∀ x ∈ D, h n (X.cons u x) = h (n + 1) (X.cons t x)
  seam_vel : ∀ n, ∀ x ∈ D, pd 0 (h n) (X.cons u x) = pd 0 (h (n + 1)) (X.cons t x)

/-- Pointwise decay of all such chains. -/
def Dies (P : (X 4 → E) → X 4 → E) (k : ℕ∞)
    (bc : Boundary) (D : Set (X 3)) (t u : ℝ) : Prop :=
  ∀ h, ClassicalChain P k bc D t u h →
    ∀ x ∈ cyl D t u, Tendsto (h · x) atTop (𝓝 0)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
