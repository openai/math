module

public import OAI.MathematicalPhysics.NewtonianGravity.Geographic
public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.NCCoord

/-!
# Reference terminal

Reference data read on the isolated columns (Paper I §§ZB–C). One matched
pair per flight, i.e., per edge. At either end a reference includes:

* the narrow root solve;
* raw orbital data: speed and relative ellipse (in geographic frame,
  normalized by circular momentum);
* unit pole, and two yaws measured in its meridian:
  * longitude of the raw limiting ray;
  * yaw for the level coordinates near the processor.

When reflected, inversion through the origin turns the raw limiting rays
into the physical ones. Neither the speed nor the pole changes.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Geographic

/-- Sign convention for inversion. -/
def parity : Bool → ℝ
  | false => 1
  | true => -1

abbrev Root (d : ℕ) := Fin d → ℝ
abbrev Orbit (d : ℕ) := ℝ × Center d

/-- Reference for one terminal. -/
abbrev Tip (d : ℕ) := (Root d × Orbit d) × Biv d × ℝ × ℝ

variable {d : ℕ}

namespace Tip

variable (t : Tip d)

def root := t.1.1
def orbit := t.1.2
def pole := t.2.1
def yaw := t.2.2.1
def level := t.2.2.2

/-- Limiting rays in physical coordinates, momenta divided by circular momentum. -/
def rays (sign ratio : ℝ) : Rays d :=
  sign • rotate (Spinor.meridian t.pole).frame (reduced t.yaw ratio t.orbit.2)

end Tip

/-- Orientation near which all the poles can be chosen. -/
def poleSeed (d : ℕ) : Biv d :=
  if d = 2 then north d else east d

/-- Accuracy/geometric conditions at one reference.

* `sign` is ±1 (reflected or not);
* `ratio` is magnitude of triple angular momentum divided by circular momentum;
* `speed` and `ray` are the two required readings for the match;
* `δ` is a small positive margin for nonrectilinearity. -/
structure Hit (δ : ℝ) (t : Tip d) (sign ratio speed : ℝ) (ray : V d) : Prop where
  unit : ‖t.pole‖ = 1
  pole : ‖t.pole - poleSeed d‖ ≤ 0.01
  plane : d = 2 → t.pole = north d
  yaw : |t.yaw| ≤ 10
  shape : ‖t.orbit.2‖ ≤ 0.1
  area : |Center.area d t.orbit.2| ≤ ratio / 10
  speed : t.orbit.1 = speed
  ray : (t.rays sign ratio).1.1 = ray
  direction : ‖(t.rays sign ratio).2.1 - axis d 0‖ ≤ 0.01
  momentum : ‖(t.rays sign ratio).2.2‖ ∈ Set.Icc δ 0.1

end OAI.MathematicalPhysics.NewtonianGravity.One.Match
