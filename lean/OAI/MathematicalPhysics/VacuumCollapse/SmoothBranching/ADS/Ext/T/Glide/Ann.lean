module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Annular chart data

Vocabulary for the glider geometry of ADS `tglide`. Used both for
symbolic data (ZoomCalc) and raw data (real).

Chart coordinates `(t,z,p,s)`. The metric is stationary toric; `t`
is coordinate time and `z` longitude, in each case using the
**computational** coordinates of the given problem. The meridian
variables are

* `p` constant on each glider, increasing towards the active side;
* `s` affine parameter normalized to 2π per circuit; `s = 0` the
  right equatorial crossing.

The metric needn't be circular in these coordinates.

Three widths in `p`, around `p₀`:

* `wide`: the annulus;
* `near`: a smaller band e.g. with the pocket convexity;
* `quiet`: a still smaller band within which we work with the
  stationary vacuum metric for station placement.

The widths have different roles from the **rates** at which data
may vary, particularly at high derivative orders. Even on the
wider bands, the rates can be set by small transition widths like
`quiet`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

local notation "V " R:arg => Fin 4 → R

/-- A stationary spine: annulus and glider data (no depth origin).
The fields here specify values only; see further files for conditions
on them and in particular for *domains*.
-/
structure Spine (R : Type) where
  /-- Computational Cartesian metric on annulus. -/
  gCart : (V R) → Matrix (Fin 4) (Fin 4) R
  /-- Chart to computational Cartesian. -/
  chart : (V R) → V R
  /-- Local branch of inverse, centered at given pair of angular values (z,s). -/
  unchart : (R × R) → (V R) → V R
  /-- The value of p in Cartesian, extended (by clamping) beyond the annulus. -/
  pitch : (V R) → R
  p₀ : R
  wide : R
  near : R
  quiet : R

  /-- +1 private, −1 main. The quiet-side normal is this times the normal outward
  from the loop. -/
  orient : R
  /-- Depth conversion. 1 private, small on main. -/
  a : R
  /-- Physical length unit for glider calculations, roughly loop radius. -/
  len : R
  /-- √3 (time conversion constant on the Schwarzschild ridge). -/
  red : R

  /-- Constants for the pp boost:
  ∂u = ut ∂t + uz ∂z, ∂v = vz ∂z. Thus velocity pairing is taken in
  physical metric divided by len². -/
  ut : R
  uz : R
  vz : R
  /-- Normalization for the tangent k. Its pp momenta against (∂u,∂v) are
  (−E ℓ, ℓ), E = −orient·p. -/
  ℓ : R → R
  /-- Tangent components at (p,s) in the coordinate basis (t,z,p,s). -/
  k : R → R → V R
  /-- Mean drifts of k in t,z. -/
  τ : R → R
  dz : R → R

  /-- From Gaussian coordinates (t,z,n,s) near a given p to chart.
  n normal in length units, positive toward quiet. At n = 0 the t,z
  change by periodic fiber shifts: the (t,z) tangent components in
  Gaussian are exactly the mean drifts. -/
  gauss : R → (V R) → V R
  ungauss : R → (V R) → V R

  /-- Plane data in conventions of ADS `jfabric` (and our J development).
  Two arguments (p,s) in that order; Φ and Ω have just argument p.
  -/
  A : R → R → R
  B : R → R → R
  C : R → R → R
  ρ : R → R → R
  ξ : R → R → R
  Φ : R → R
  Ω : R → R

deriving Inhabited

/-- Marked annulus. Adds depth origin and pocket markers. -/
structure Ann (R : Type) extends Spine R where
  pdag : R
  /-- On main, small positive angular offsets at right and left equators,
  marking pockets on each side by ±offset. -/
  offR : R
  offL : R
  /-- Pocket margin in angle s. -/
  door : R
deriving Inhabited

/-- A rational grid point (p/q) in the arithmetic. -/
structure Grid (R : Type) where
  p : R
  q : R
deriving Inhabited

/-- Placement data at a step: the pitch of the junction and two grids,
for junction and emission. Independent of the number of tests in any later
program. -/
structure Spot (R : Type) where
  pJ : R
  j : Grid R
  e : Grid R
deriving Inhabited

variable {R : Type} [Field R]

namespace Spine
variable (b : Spine R)

/-- Physical length unit for the pocket calculations. -/
def pocketUnit : R := b.len / b.a

def E (p : R) : R := -b.orient * p

/-- Translation fields in moving plane calculations. The transverse one
∂Y = ct ∂t + cz ∂z is −orient/ℓ times ∂u + E ∂v; ∂U = cu ∂z
is ∂v/ℓ. Thus g(k,∂Y) = 0, g(k,∂U) = 1 in length units.
-/
def ct (p : R) : R := -b.orient / b.ℓ p * b.ut
def cz (p : R) : R := -b.orient / b.ℓ p * (b.uz + b.E p * b.vz)
def cu (p : R) : R := b.vz / b.ℓ p

variable [LinearOrder R]

def Wide (p : R) : Prop := |p - b.p₀| < b.wide
def Near (p : R) : Prop := |p - b.p₀| < b.near
def Quiet (p : R) : Prop := |p - b.p₀| < b.quiet

/-- Domain of a branch of inverse chart. -/
def Branch (c : R × R) (X : V R) : Prop :=
  ∃ q : V R, b.Wide (q 2) ∧ |q 1 - c.1| < 2 ∧ |q 3 - c.2| < 2 ∧ b.chart q = X

end Spine

namespace Ann
variable (b : Ann R)

/-- Depth (positive active). -/
def x (p : R) : R := b.a * (p - b.pdag)
/-- Inverse of `x`. -/
def atDepth (x : R) : R := b.pdag + x / b.a

/-- Clipped depth on Cartesian. -/
def level (X : V R) : R := b.x (b.pitch X)

/-- Conversion from pocket units to chart.
The last two pocket coordinates are (x, a·s). Metric in pocket
units is close to Minkowski (not necessarily in high jets!). -/
def pocket (u : V R) : V R :=
  ![u 0 * b.pocketUnit * b.red, u 1 * b.pocketUnit / 3,
    b.atDepth (u 2), u 3 / b.a]

def unpocket (q : V R) : V R :=
  ![q 0 / b.red / b.pocketUnit, q 1 * 3 / b.pocketUnit,
    b.x (q 2), q 3 * b.a]

theorem x_atDepth (ha : b.a ≠ 0) (x : R) : b.x (b.atDepth x) = x := by
  rw [Ann.x, atDepth, add_sub_cancel_left, mul_div_cancel₀ _ ha]

theorem atDepth_x (ha : b.a ≠ 0) (p : R) : b.atDepth (b.x p) = p := by
  rw [atDepth, x, mul_div_cancel_left₀ _ ha, add_sub_cancel]

end Ann

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
