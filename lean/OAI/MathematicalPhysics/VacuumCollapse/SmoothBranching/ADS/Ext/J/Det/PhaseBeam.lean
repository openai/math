module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Twig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HardTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore

/-!
# Branch phases in the junction

References:

* ADS, jfabric ("Distinguishing the collisions ...", "Variation of the
  symbol at an event").
* F, E5 ("The symbol at a collision of five ovals").

This file specifies geometry for a single oscillator leg. Macroscopic
normalization: `a.q` here is what ADS usually calls scaled charge (charge
divided by n); `a.I` is the action per unit charge, not F's signed action.
Cartesian event-screen coordinates are X=x/ρ and s.

On the branch of an oval away from its turns we can use the ordinary
position-projected oscillator phase (integrating momentum from the
center of the oval). There are two versions of the leg phase.

* `strip`: drop all common and pitch-linear terms per unit charge.
  Convenient to combine across legs which conserve toric momenta, even
  to work with slightly inexact conservation.
* `full`: restore them. Gradient is the full physical null momentum
  covector in Penrose coordinates.

Both include scaled charge and neither includes spin or radial phase
constants (accounted on each branch via the scalar principal amplitude
`scone`). A `BeamTheory` contract records phase decomposition and
calculus, on a plane of any valid width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

namespace Beam

variable [Zoom]

/-- Event-screen coordinates (X,s). -/
abbrev Screen := Fin 2 → K

def point {N : ℕ} (e : Event K N) : Screen := ![e.X, e.s]

/-- Encode the two branches by Bool. -/
def sgn : Bool → K
| false => -1
| true => 1

def branch (v : K) : Bool := decide (0 < v)

/-- The scalar oscillator phase, based at the center. -/
def primitive (I Z : K) : K :=
  ∫ᶻ t, (2*I - t^2).sqrt ∂boxZ 0 Z

variable (p : Plane)

/-- From Penrose coordinates (Y,U,x,s). -/
def screen (u : K4) : Screen := ![u 2 / p.ρ (u 3), u 3]

/-- Back to Penrose coordinates, taking toric position zero. -/
def slice (z : Screen) : K4 := section4 (p.ρ (z 1) * z 0) (z 1)

def shear (u : K4) : K :=
  u 1 + difZ p.ρ (u 3) 1 * p.ρ (u 3) / 2 * (screen p u 0)^2

def shift (u : K4) : K :=
  u 0 + p.D (u 3) * screen p u 0

variable (a : Leg K)

def Z (z : Screen) : K := z 0 - p.d (z 1) * a.y

def rad (z : Screen) : K := p.dome.rad a (z 0) (z 1)

/-- Velocity on the branch. -/
def V (b : Bool) (z : Screen) : K := sgn b * (rad p a z).sqrt

/-- Phase per unit scaled charge in `strip`. -/
def eik (b : Bool) (z : Screen) : K :=
  let s := z 1
  sgn b * primitive a.I (Z p a z) - a.I * p.ψ s -
      a.y^2 / 2 * (p.d s * p.D s + p.W s)

def strip (b : Bool) (z : Screen) : K := a.q * eik p a b z

def full (b : Bool) (u : K4) : K :=
  strip p a b (screen p u) + a.q * shear p u + a.q * a.y * shift p u

def px (z : Screen) (v : K) : K :=
  difZ p.ρ (z 1) 1 * z 0 + (v + p.D (z 1) * a.y) / p.ρ (z 1)

def crossY (z : Screen) : K :=
  (a.y - p.B (z 1) * (p.ρ (z 1) * z 0)) / p.A (z 1)

def ps (z : Screen) (v : K) : K :=
  -(((px p a z v)^2 + (crossY p a z)^2 - p.C (z 1) * (p.ρ (z 1) * z 0)^2) / 2)

/-- Scaled null covector. -/
def momentum (z : Screen) (v : K) : K4 :=
  a.q • ![a.y, 1, px p a z v, ps p a z v]

def momC (z : Screen) (v : K) : Fin 4 → KC :=
  fun i => momentum p a z v i

def eta (z : Screen) (v : K) : Fin 4 → KC :=
  ![(a.spin * p.A (z 1)) • KC.I, 0, 1, -(px p a z v + (a.spin * crossY p a z) • KC.I)]

/-- Lifted circular polarization. -/
def polarization (z : Screen) (v : K) : KM :=
  Matrix.of fun i j => eta p a z v i * eta p a z v j / 2

/-- Maslov factor uses signed velocity times signed charge.
Intended for nonzero velocity and charge. -/
def maslov (level v : K) : K := -(a.q / |a.q| * sgn (branch v) * (K.pi * level / 2))

/-- Scalar principal amplitude on the ray (given level and velocity).
Omits a per-leg factor independent of the event and branch. -/
def scone (level : K) (z : Screen) (v : K) : KC :=
  KC.phase (a.spin * p.S (z 1) + maslov a level v) /
    (2 * |a.q| * p.A (z 1) * p.ρ (z 1) * |v|).sqrt

/-! ## Domains for price regularity -/

/-- Regular regime for a leg shape. -/
structure Good : Prop where
  price : Price 0 a
  charge : ExactPrice 0 a.q

/-- Away from the turns on this scale. -/
structure Interior (z : Screen) : Prop where
  price : Price 0 z
  pos : 0 < rad p a z
  gap : ExactPrice 0 (rad p a z)

def Regular (u : K4) : Prop := Price 0 u ∧ Interior p a (screen p u)

structure Slow {A B R S : Type} [Reps A R] [Reps B S] [AddCommGroup A]
    [Prices A] [Prices B] [Arcs A] [Arcs B]
    (w : ℝ) (f : A → B) (D : A → Prop) : Prop where
  lifts : LiftsOn f {x | D x}
  hol {x} : D x → Hol f (disc w x)
  price {x} : D x → Price 0 (f x)

/-! ## Laws -/

/-- Phase and amplitude on a branch. -/
structure RayFacts (p : Plane) (w : ℝ) (a : Leg K) : Prop where
  interior {z y} : Interior p a z → y ∈ disc 0 z → Interior p a y
  regular {u v} : Regular p a u → v ∈ disc 0 u → Regular p a v

  Z : Slow w (Beam.Z p a) (Price 0)
  rad : Slow w (Beam.rad p a) (Price 0)
  momentum : Slow w (fun zv : Screen × K => Beam.momentum p a zv.1 zv.2) (Price 0)
  polarization : Slow w (fun zv : Screen × K => Beam.polarization p a zv.1 zv.2) (Price 0)

  velocity (b) : Slow w (V p a b) (Interior p a)
  unit (b) {z} : Interior p a z → ExactPrice 0 (V p a b z)
  maslov (l b) {z} : Interior p a z →
    Beam.maslov a l (V p a b z) = -(a.q / |a.q| * sgn b * (K.pi * l / 2))
  scone (l b) : Slow w (fun z => Beam.scone p a l z (V p a b z)) (Interior p a)

  strip (b) : Slow w (Beam.strip p a b) (Interior p a)
  full (b) : Slow w (Beam.full p a b) (Regular p a)
  eikonal (b) {u} : Regular p a u → ∀ v,
    difZ (Beam.full p a b) u v =
      Beam.momentum p a (screen p u) (V p a b (screen p u)) ⬝ᵥ v

structure Laws (p : Plane) (w : ℝ) : Prop where
  ray {a : Leg K} : Good a → RayFacts p w a
  screen : Slow w (Beam.screen p) (Price 0)
  slice : Slow w (Beam.slice p) (Price 0)
  shear : Slow w (Beam.shear p) (Price 0)
  shift : Slow w (Beam.shift p) (Price 0)
  inverse (z) : Beam.screen p (Beam.slice p z) = z

  metric (z) : EE.IsMetric (p.rest.gc (Beam.slice p z))
  ray_vector (a : Leg K) (z v) : (p.metric (Beam.slice p z))⁻¹ *ᵥ momentum p a z v =
    a.q • mast p ((z 0,z 1),a.y,v)
  polar {a : Leg K} (spin : a.spin = 1 ∨ a.spin = -1) (z v) :
    Tree.Polar (p.rest.gc (Beam.slice p z)) (momC p a z v) (polarization p a z v)
  symbol {a : Leg K} (spin : a.spin = 1 ∨ a.spin = -1) (z v) :
    let g := p.rest.gc (Beam.slice p z)
    EE.symbol g g⁻¹ (momC p a z v) (polarization p a z v) = 0

variable [Request] [Design] [Forecast]

/-- Matching the oscillator convention for a note of arbitrary key.
Centered oscillator argument is `Z`. Includes either sign of charge. -/
structure Compare (s : Stage) (m : Note) (a : Leg K) : Prop where
  center (u : K4) :
    Z s.toPlane a (screen s.toPlane u) = (u 2 - m.pitch * s.ξ (u 3)) / s.ρ (u 3)
  energy (z) :
    WF.Radial.energy |m.q| m.level (Z s.toPlane a z) = rad s.toPlane a z
  phase (b) (u : K4) :
    let p := s.toPlane
    s.n * full p a b u =
      p.phase m.lab m.spin u +
        m.q / |m.q| * sgn b * WF.Radial.action |m.q| m.level
          (Z p a (screen p u)) -
        m.spin * p.S (u 3) - p.Λ m * p.θ (u 3)

end Beam

/-- Interface to oscillator phase calculus on a regular plane. -/
class BeamTheory : Prop where
  laws [Zoom] {p : Plane} {w} : p.Valid w → Beam.Laws p w
  compare [Zoom] [Request] [Design] [Forecast] {s : Stage} : s.Valid →
    ∀ m : Note, m.q ≠ 0 → Beam.Compare s m (asLeg s m.flat)

namespace Beam
variable [Zoom]

theorem sq_sgn (b) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

theorem V_sq {p : Plane} {a z} (hr : 0 ≤ rad p a z) (b) :
    V p a b z ^ 2 = rad p a z := by
  rw [V, mul_pow, sq_sgn, one_mul, K.sq_sqrt hr]

theorem branch_V {p : Plane} {a z} (hr : 0 < rad p a z) (b) :
    branch (V p a b z) = b := by
  have h := K.sqrt_pos.mpr hr
  cases b <;> simp [branch, V, sgn, h, h.le]

theorem V_branch {p : Plane} {a z} {v : K} (hv : v^2 = rad p a z) :
    V p a (branch v) z = v := by
  rw [V, ← hv, ← sq_abs v, K.sqrt_sq (abs_nonneg v)]
  rcases le_or_gt v 0 with h | h
  · simp [sgn, branch, h.not_gt, abs_of_nonpos h]
  · simp [sgn, branch, h, abs_of_pos h]

theorem eta_light (p : Plane) (a z v) : eta p a z v 1 = 0 := rfl

theorem polarization_light (p : Plane) (a z v i) :
    polarization p a z v i 1 = 0 := by simp [polarization, eta_light]

theorem momentum_one (p : Plane) (a z v) : momentum p a z v 1 = a.q := by
  simp [momentum]

end Beam

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
