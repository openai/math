module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Flown

/-!
# Half-circuit test

For twist-free screen frames on a glider arc. Write x,y for the two
displacements (normal and Y respectively). In plane variables the
Jacobi problem reads

    x''+k x = f b,
    A² y'=b−B x

for a constant b. Use columns

    U=(ξ, shift),   V=(radial, axial),

with b=1 and b=0 respectively. U is shared with the central
congruence. Use V + U/5 for rotation. Up to choice of frame
orientation, torque (area rate with covariant velocity) is

    x(A y)' − (A y)x' + B/(2A) (x²+(A y)²).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Half

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] (p : J.Plane) (c : K)

def shift (s : K) : K := -2/5 + p.W s - p.W c

def radial (s : K) : K := p.ρ c * p.ρ s * K.sin (p.ψ s - p.ψ c)

def axial (s : K) : K :=
  p.ξ s * difZ (radial p c) s 1 - difZ p.ξ s 1 * radial p c s

def area (s : K) : K := p.ξ s * axial p c s - shift p c s * radial p c s

def x (s : K) : K := radial p c s + p.ξ s / 5

def y (s : K) : K := axial p c s + shift p c s / 5

def z (s : K) : K := p.A s * y p c s

def torque (s : K) : K :=
  x p c s * difZ (z p c) s 1 - z p c s * difZ (x p c) s 1 +
    p.B s / (2 * p.A s) * (x p c s ^ 2 + z p c s ^ 2)

/-- The half-circuit test at center c. -/
def Test : Prop :=
  ∀ s : K, |s - c| ≤ K.pi / 2 → 1/100 ≤ area p c s ∧ torque p c s ≤ -(1/100)

def Both : Prop := Test p (K.pi / 2) ∧ Test p (3 * K.pi / 2)

def Ready (b : Spine K) : Prop :=
  ∀ p : K, b.Quiet p → Both (b.plane p)

namespace Short

/-! Short arcs across an equator of the main glider.
Here we use shift zero at center, and just V for rotation. -/

def shift (s : K) : K := p.W s - p.W c

def area (s : K) : K := p.ξ s * axial p c s - shift p c s * radial p c s

def z (s : K) : K := p.A s * axial p c s

def torque (s : K) : K :=
  radial p c s * difZ (z p c) s 1 - z p c s * difZ (radial p c) s 1 +
    p.B s / (2 * p.A s) * (radial p c s ^ 2 + z p c s ^ 2)

def Test (d : K) : Prop :=
  ∀ s : K, |s - c| ≤ 2 * d → 1/100 ≤ area p c s ∧ torque p c s ≤ -(1/100)

def Ready (b : Ann K) : Prop :=
  ∀ a, b.toSpine.Quiet a →
    Test (b.toSpine.plane a) 0 b.offR ∧ Test (b.toSpine.plane a) K.pi b.offL

end Short

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Half
