module

public import OAI.MathematicalPhysics.NewtonianGravity.Geographic
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple
open Geographic
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Inner radial stationarity and acceleration test for being a transverse
apocenter. The scalar functions in the test are the first and second time
derivatives of half the squared distance. -/
structure Split.IsApo (s : Split) (m : M) (z : Pt d) : Prop where
  dom : z ∈ s.dom m
  stop : ⟪z.1.2, z.2.2⟫ = 0
  strict : ⟪z.2.2, z.2.2⟫ + ⟪z.1.2, (s.accel m z.1).2⟫ < 0

/-- Radial pair for position x and velocity v. -/
def radial (x v : V d) : Pair :=
  (‖x‖, ⟪unitDir x, v⟫)

/-- Direction and its conjugate momentum. -/
def ray (x v : V d) : Ray d :=
  (unitDir x, ‖x‖ • (v - ⟪unitDir x, v⟫ • unitDir x))

def outerRad (z : Pt d) := radial z.1.1 z.2.1
def innerRad (z : Pt d) := radial z.1.2 z.2.2
def outerRay (z : Pt d) := ray z.1.1 z.2.1
def innerRay (z : Pt d) := ray z.1.2 z.2.2
def rays (z : Pt d) : Rays d := (outerRay z, innerRay z)

/-- Apocenter reconstruction before the energy solve:
both rays with cotangents, outer radial pair, inner distance `ρ`. -/
def apoState (rays : Rays d) (rp : Pair) (ρ : ℝ) : Pt d :=
  ((rp.1 • rays.1.1, ρ • rays.2.1),
   (rp.2 • rays.1.1 + rp.1⁻¹ • rays.1.2, ρ⁻¹ • rays.2.2))

/-- Homogeneous primitive (-contraction with infinitesimal similarity). -/
def homPrim (z v : Pt d) : ℝ :=
  -(pairing d z.2 v.1) - 2 * pairing d z.1 v.2

end OAI.MathematicalPhysics.NewtonianGravity.Triple
