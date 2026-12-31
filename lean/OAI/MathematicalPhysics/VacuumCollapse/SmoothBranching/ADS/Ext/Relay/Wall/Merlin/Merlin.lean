module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Course
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Roof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseCloud

/-!
# Geometry of the wall pair

We give geometric estimates for the two wall pencils. For this purpose all
we require of the actual pencils is sufficiently strong C¹ convergence
to the leading formulas. In particular we needn't assume control on a
curvature derivative.

* `Atlas`: single-wedge picture. Includes global non-folding, determinant
  and inverse estimates. Includes the roof bound and coverage results.
* `Touch`: two-wedge picture. Includes the waist switch, strict crossing
  direction and pitch transversality.
* `Book`: uniform conclusions. `p` real and small. All in K.
* `Table`: assembly contract, either `decant` (in-cloud) or `uniform`.

The results cost certain powers of the wedge width `p`. For the C¹
closeness given by `Course.Ready`, and the resolution `d` used to test
the coincidence conditions, it's enough to have a hierarchy

  C¹ error ≪ d ≪ 1

with each "≪" gaining a sufficiently high fixed power of `p`. In
particular these ratios needn't themselves have small price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open Set Wall Wall.Course
open ZoomCalc.Cart (size)

/-! ## Single wedge -/

section
variable [Zoom]

def ep (p : K) : K := K.sqrt p * p

/-- Sine of colatitude relative to width. -/
def ratio (p : K) (x : State K) := K.sqrt (1 - (x.2.1 2)^2) / p

/-- Position in aperture, measured from the lower bound. -/
def gap (p : K) (w : Copy) (z : Param K) := z.1 1 - low p w

/-- Approximate inverse Jacobian statements: here `h` in parameter
space maps to `k` in state space. The two dual formulas give aperture and
travel time as read from the meridian tangent (`-k.2.1 2`, `k.2.2`). -/
structure Dual (p d : K) (w : Copy) (a t : K) (h : Param K) (k : State K) : Prop where
  upper : size k ≤ size h / p^6
  lower : size h ≤ size k / p^6
  aperture :
    |h.1 1 - (radialDot p w a t * (- k.2.1 2) - K.cos a * K.sin t * k.2.2)
      / meridianDet p w a t| ≤ d * size k
  time :
    |h.2 - (-(slope p w a t) * (- k.2.1 2) + K.sin a * K.cos t * k.2.2)
      / meridianDet p w a t| ≤ d * size k

/-- In the polar trench, aperture and travel time nearly decouple. -/
structure Alignment (p : K) (z : Param K) (x v : State K) : Prop where
  aperture : |z.1 1 / p - ratio p x| ≤ 1e-6
  time : |z.2| ≤ 1e5 * ep p
  radial : |x.2.2 - 0.116 - 0.0001 * z.2| ≤ 1e-8 * ep p
  speed : v.2.2 ∈ Icc 0.000099 0.000101

/-- Axial pairing with the angular component of a tangent. -/
def axial (x v : State K) := spin x.2.1 ⬝ᵥ v.2.1

structure Flight (p d : K) (w : Copy) (a : K) (x v : State K) : Prop where
  speed : size v ≤ 10
  time : |v.1 - K.sqrt 27| ≤ d
  pitch : |axial x v + w.sign * K.sin a| ≤ d
  tilt : |axial x v + w.sign * a| ≤ p^2

/-- Testing the chart against velocities with substantial axial pitch. -/
structure Test (x v : State K) : Prop where
  time : v.1 = K.sqrt 27
  norm : v.2.1 ⬝ᵥ v.2.1 ≤ 1.00001
  pitch : 0.01 ≤ |axial x v|
  radial : |v.2.2| ≤ 1e12

/-- Pointwise estimates on a wedge. Here `x = c z` and
`H = roofK p₀ (x.2.1 2)` (with `p` coming from real `p₀`). -/
structure Reading (p d : K) (w : Copy) (c : Course K)
    (z : Param K) (x : State K) (H : K) : Prop where
  radial : x.2.2 ∈ Icc 0.10 0.22
  date : |x.1 - z.1 2| ≤ 7
  vertical : 0.39 ≤ x.2.1 2
  meridian : meridianDet p w (z.1 1) z.2 ∈ Icc (p^2) (1/p^2)
  dual (h) : Dual p d w (z.1 1) z.2 h (difZ c z h)
  tangent (h) : x.2.1 ⬝ᵥ (difZ c z h).2.1 = 0
  place (s b h) :
    difZ (c.place s b) z h = flip b (packVar s x (difZ c z h))
  surj {s} (b) : 0 < s → s ≤ 1 → Function.Surjective (difZ (c.place s b) z)
  wing : Flight p d w (z.1 1) x (c.speed z)
  scan {h k} : Test x (difZ c z h) → |k| ≤ p →
    h.1 2 / K.sqrt 27 + k * h.1 0 ∈ Icc 1e-5 10
  glance {h k} : ratio p x ∈ Icc 0.12 0.8 → |x.2.2 - 0.116| ≤ 2 * ep p →
    |k| ≤ 0.012*p → (difZ c z h).1 ∈ Icc 3 7 →
    size (difZ c z h).2.1 ≤ 1.1 → |(difZ c z h).2.2| ≤ 1e-10 →
    h.1 2 / K.sqrt 27 + k * h.1 0 ∈ Icc 0.3 2
  /-- Inverse Lipschitz throughout the sheet up to deck choice. -/
  lips {y} : y ∈ sheet p → |y.1 0 - z.1 0| ≤ K.pi →
    size (y - z) ≤ size (c y - x) / p^6
  /-- Inverse exists throughout a neighborhood. -/
  inverse {b : State K} : b.2.1 ⬝ᵥ b.2.1 = 1 → size (b-x) ≤ p^25 →
    ∃ y ∈ band p, c y = b ∧ size (y-z) ≤ size (b-x) / p^6
  turn : |z.2| ≤ 1e6 * ep p →
    |x.2.2 - 0.116 - 0.0001 * z.2| ≤ 1e-8 * ep p ∧
      (c.speed z).2.2 ∈ Icc 0.000099 0.000101
  alignment : ratio p x ≤ 0.8 → |x.2.2 - 0.116| ≤ 2 * ep p →
    Alignment p z x (c.speed z)
  roof : low p w - p^100*d ≤ z.1 1 → 0.116 + 0.01*ep p ≤ x.2.2 → x.2.2 < H + d
  /-- Near the roof (at sufficient height), must be on the minus
  wedge, at low aperture, having already passed the turn. -/
  face : low p w - p^100*d ≤ z.1 1 → 0.116 + 0.1*ep p ≤ x.2.2 →
    H - p^29 ≤ x.2.2 → w = .minus ∧ gap p w z ≤ p^2 ∧ 100*ep p ≤ z.2

/-- Single-wedge geometry. Here `H` is the `roofK` profile. -/
structure Atlas (p d : K) (H : K → K) (w : Copy) (c : Course K) : Prop where
  read {z} : z ∈ sheet p → Reading p d w c z (c z) (H ((c z).2.1 2))
  sound {s} : 0 < s → s ≤ 1 → c.Sound p s
  /-- Coverage of the trench by either wedge. -/
  trench {x : State K} : x.2.1 ⬝ᵥ x.2.1 = 1 → 0 ≤ x.2.1 2 →
    ratio p x ∈ Icc 0.12 0.8 → |x.2.2 - 0.116| ≤ 2 * ep p →
    ∃ z ∈ sheet p, c z = x
  /-- Coverage by the minus wedge, in a border below the roof;
  also an infill below the roof near the pole. -/
  cover {x : State K} : w = .minus → x.2.1 ⬝ᵥ x.2.1 = 1 → 0.50 ≤ x.2.1 2 →
    0.116 + 0.1*ep p ≤ x.2.2 → x.2.2 ≤ H (x.2.1 2) - d →
    (H (x.2.1 2) - 3*p^30 ≤ x.2.2 ∨ ratio p x ≤ 0.45) →
    ∃ z ∈ sheet p, c z = x ∧ |z.2| ≤ 1.10 ∧ p^50*d ≤ gap p w z ∧
      p^50*d ≤ high p w - z.1 1

/-! ## Meeting of two wedges -/

/-- If the two wedges near-coincide and their residual apertures
also nearly coincide: one enters, the other leaves. -/
structure Cross (p d : K) (c e : Course K) (z y : Param K) : Prop where
  plus : z.2 ∈ Ioc 0 (p^8)
  minus : y.2 ∈ Ioc 0 (p^8)
  enter {h} : size (difZ e y h - c.speed z) ≤ d → p^20 ≤ h.1 1
  leave {h} : size (difZ c z h - e.speed y) ≤ d → h.1 1 ≤ -(p^20)

/-- Waist switch: in the trench, which wedge has lower residual aperture
depends on the height. -/
structure Switch (p : K) (z y : Param K) (R : K) : Prop where
  left : R ≤ 0.116 + p^9*K.sqrt p → gap p .minus y + p^20 ≤ gap p .plus z
  right : 0.116 + 0.1*ep p ≤ R → gap p .plus z + p^20 ≤ gap p .minus y

/-- Meeting of plus `(c,z)` and minus `(e,y)`, at nearly the
same state (ignoring date). The pitch tests express transversality
even to a pitched tile coordinate on the other wedge. -/
structure Touch (p d : K) (c e : Course K) (z y : Param K) : Prop where
  aperture : |z.1 1 - y.1 1| ≤ 0.01*p
  angle : p^3 ≤ size ((c.speed z).2.1 - (e.speed y).2.1)
  inMinus {h k} : size (difZ e y h - c.speed z) ≤ d → 0.005*p ≤ k →
    p^10 ≤ h.1 2 / K.sqrt 27 - k * h.1 0
  inPlus {h k} : size (difZ c z h - e.speed y) ≤ d → 0.005*p ≤ k →
    p^10 ≤ h.1 2 / K.sqrt 27 + k * h.1 0
  cross : |gap p .plus z - gap p .minus y| ≤ d → Cross p d c e z y
  waist : ratio p (c z) ≤ 0.8 → |(c z).2.2 - 0.116| ≤ 2 * ep p →
    Switch p z y (c z).2.2

/-! ## Book of uniform estimates -/

/-- A ready chart with sufficiently small error. -/
def FitChart (p d : K) (w : Copy) (c : Course K) : Prop :=
  ∃ err tiny, err ∈ Icc 0 (p^500 * d) ∧ c.Ready p w err tiny

/-- Estimates at resolution `d`. -/
structure Page (p d : K) (H : K → K) : Prop where
  atlas {w c} : FitChart p d w c → Atlas p d H w c
  touch {c e z y} : FitChart p d .plus c → FitChart p d .minus e →
    z ∈ sheet p → y ∈ sheet p → size ((c z).2 - (e y).2) ≤ d → Touch p d c e z y

structure Book (p : ℝ) : Prop where
  page {d} : 0 < d → d ≤ (K.real p)^500 → Page (K.real p) d (roofK p)
  roof (v) : roofK p v ∈ Icc 0.10 0.22

end

open ZoomCalc.Cloud

/-- All estimates available once the real `p > 0` is sufficiently small. -/
class Table : Prop where
  decant : ∀ [Overcast] (p : [Drop] → ℝ),
    Fell (0 < K.real p) → K.real p ≺ᶜ 1 → Fell (Book p)

theorem Table.uniform [Table] :
    ∃ c : ℝ, 0 < c ∧ ∀ [Zoom] (p : ℝ), 0 < p → p ≤ c → Book p := by
  suffices h : ∃ c : ℝ, 0 < c ∧ ∀ [Zoom] (d : K),
      0 < d → d ≤ K.real c → ∀ p, d = K.real p → Book p from by
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c,hc, fun p hp hpc =>
      h _ (by simpa using K.real_strictMono hp) (K.real_strictMono.monotone hpc) _ rfl⟩
  apply Cloud.uniform (p := fun d => ∀ p, d = K.real p → Book p)
  · intro _ d hd sd
    drip p e
    exact Table.decant p ((e.and hd).mono (fun h => h.1 ▸ h.2))
      ((CBound.of_le (e.mono (fun h => le_of_eq (congrArg _ h.symm)))).trans_strict sd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin
