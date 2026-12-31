module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tangent meridian directions

Four-dimensional Lorentz algebra for placements and chamber momentum tests
(cf. ADS `dann`, pitch and launch prescriptions). Pocket coordinates are
(T, Z, x, Y) with x a depth; meridian means in particular that covariant
Z component is zero.

* `heading g neg q`: null covector with leading component one, pitch q,
  tangent (after raising) to x = constant. `forward` is its negative dual.
* `frame g neg`: null frame adapted to the zero-pitch direction.
* `MeridianTheory`: facts in the symbolic field when g is close to Minkowski.

We specify sums/projections rather than solve by choice, to have rendering
formulas simultaneously. This file uses no orientation convention on
spacetime beyond the coordinates; `neg = false` sends the ray toward increasing Y.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Matrix

abbrev Vec (R : Type) := Fin 4 → R
abbrev Mat (R : Type) := Matrix (Fin 4) (Fin 4) R

/-- Root used in pocket-coordinate formulas (over K and for rendering). -/
class Roots (R : Type) where
  root : R → R

export Roots (root)

instance : Roots ℝ := ⟨Real.sqrt⟩

instance [Zoom] : Roots K := ⟨K.sqrt⟩

section Formula

variable {R : Type} [Field R]

namespace Meridian

def mink : Mat R :=
  !![-1, 0, 0, 0;
      0, 1, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 1]

/-- Metric in the null frame. -/
def nullGram : Mat R :=
  !![ 0,-1, 0, 0;
     -1, 0, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 1]

def sign (neg : Bool) : R := if neg then -1 else 1

def stdRay (neg : Bool) : Vec R :=
  ![1, 0, 0, sign neg]

def stdHeading (neg : Bool) : Vec R :=
  ![1, 0, 0, -sign neg]

def stdFrame (neg : Bool) : Mat R :=
  !![1,        1/2,           0, 0;
     0,        0,             1, 0;
     0,        0,             0, 1;
     sign neg, -sign neg / 2, 0, 0]

/-! Gram-Schmidt in order Z, T, Y, x. -/

def pair (g : Mat R) (v w : Vec R) : R := v ⬝ᵥ (g *ᵥ w)

variable [Roots R] (g : Mat R)

def ez : Vec R := (root (g 1 1))⁻¹ • Pi.single 1 1

def projZ (i : Fin 4) : R := (g *ᵥ ez g) i

def stripZ (i : Fin 4) : Vec R :=
  Pi.single i 1 - projZ g i • ez g

def normT : R := root (-pair g (stripZ g 0) (stripZ g 0))

def et : Vec R := (normT g)⁻¹ • stripZ g 0

def stripTZ (i : Fin 4) : Vec R :=
  stripZ g i + (g *ᵥ et g) i • et g

def unit (u : Vec R) : Vec R := (root (pair g u u))⁻¹ • u

def ey : Vec R := unit g (stripTZ g 3)

def ex : Vec R :=
  unit g (stripTZ g 2 - (g *ᵥ ey g) 2 • ey g)

/-- Time coefficient in the orthonormal frame, using pitch q. -/
def time (q : R) : R := (1 - q * projZ g 0) / normT g

def yaw (neg : Bool) (q : R) : R :=
  sign neg * root (time g q ^ 2 - q ^ 2)

end Meridian

open Meridian
variable [Roots R]

/-- Ray at pitch q, tangent to a depth level, heading in the positive Y
direction if neg is false. -/
def forward (g : Mat R) (neg : Bool) (q : R) : Vec R :=
  time g q • et g - q • ez g + yaw g neg q • ey g

def heading (g : Mat R) (neg : Bool) (q : R) : Vec R :=
  -(g *ᵥ forward g neg q)

def Meridian.counter (g : Mat R) (neg : Bool) : Vec R :=
  (normT g ^ 2 / 2) • forward g (!neg) 0

/-- Null frame, columns e₊, e₋, e_z, e_x. -/
def frame (g : Mat R) (neg : Bool) : Mat R :=
  Matrix.of (fun i j =>
    ![forward g neg 0, counter g neg, ez g, ex g] j i)

theorem frame_plus (g : Mat R) (neg : Bool) :
    (frame g neg).col 0 = forward g neg 0 := rfl

theorem frame_axial (g : Mat R) (neg : Bool) :
    (frame g neg).col 2 = (root (g 1 1))⁻¹ • Pi.single 1 1 := rfl

end Formula

namespace Meridian

variable [Zoom]

/-- Pocket metric tolerance (leaving some room for small variations). -/
structure Close (g : Mat K) : Prop where
  symm : gᵀ = g
  bound (i j) : |g i j - mink i j| ≤ 2e-4

structure IsFrame (g : Mat K) (neg : Bool) : Prop where
  basis : (frame g neg)ᵀ * g * frame g neg = nullGram
  g_inv : g⁻¹ = frame g neg * nullGram * (frame g neg)ᵀ
  g_det : g.det ≠ 0
  inv : (frame g neg)⁻¹ = nullGram * (frame g neg)ᵀ * g
  det : (frame g neg).det ≠ 0
  tangent (j) : j ≠ 3 → frame g neg 2 j = 0
  bound (i j) : |frame g neg i j - stdFrame neg i j| ≤ 0.01
  price : Price 0 (frame g neg)
  price_inv : Price 0 (frame g neg)⁻¹

structure IsDirection (g : Mat K) (neg : Bool) (q : K) : Prop where
  dual : g⁻¹ *ᵥ heading g neg q = -forward g neg q
  null : heading g neg q ⬝ᵥ forward g neg q = 0
  tangent : forward g neg q 2 = 0
  leading : heading g neg q 0 = 1
  pitch : heading g neg q ⬝ᵥ (frame g neg).col 2 = q
  axial : heading g neg q 1 = q * K.sqrt (g 1 1)
  radial : heading g neg q ⬝ᵥ (frame g neg).col 3 = 0
  forward_bound (i) : |forward g neg q i - stdRay neg i| ≤ 0.01
  bound (i) : |heading g neg q i - stdHeading neg i| ≤ 0.01

end Meridian

open Meridian

class MeridianTheory : Prop where
  isFrame [Zoom] {g : Mat K} (h : Close g) (neg : Bool) :
    IsFrame g neg
  isDirection [Zoom] {g : Mat K} (h : Close g) (neg : Bool) {q : K}
      (hq : |q| ≤ 1e-4) :
    IsDirection g neg q
  arc_frame [Zoom] {g : K → Mat K} (hg : Arc g) (h : ∀ t ∈ delta, Close (g t))
      (neg : Bool) :
    Arc (fun t => frame (g t) neg)
  arc_forward [Zoom] {g : K → Mat K} {q : K → K} (hg : Arc g)
      (h : ∀ t ∈ delta, Close (g t)) (neg : Bool) (hq : Arc q)
      (hb : ∀ t ∈ delta, |q t| ≤ 1e-4) :
    Arc (fun t => forward (g t) neg (q t))
  reads_frame [Zoom] {g : Mat K} {r : Hy (Mat ℝ)} (hg : Reads g r)
      (h : Close g) (neg : Bool) :
    Reads (frame g neg) (frame r neg)
  reads_forward [Zoom] {g : Mat K} {r : Hy (Mat ℝ)} {q : K} {x : Hy ℝ}
      (hg : Reads g r) (h : Close g) (neg : Bool) (hx : Reads q x) :
    Reads (forward g neg q) (forward r neg x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
