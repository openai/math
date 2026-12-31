module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def

/-!
# Marked ray conventions (V B2.1)

Interior cylinder. The mark is a null ray with periodic direction,
decorated with its four rates and periodic Floquet profiles.

Strategy: use **scaled full phase** rather than the contact quotient.
In slice time t the frequency along the mark should be exponential
`exp(-κ t)` times periodic, with `κ > 0`. Remove this exponential,
so the mark is a periodic solution of a modified ray equation
(`drive`). In that equation mark two distinct slow modes
`exp(bᵢ t) * periodic`. Also decompose screen rotation angle as
`ω t + periodic` in a fixed frame convention.

The result is a single periodic boundary value problem `IsMark`,
square (19 scalar ODEs plus four scalar normalization conditions,
determining rates with profiles). Under good domain hypotheses
`MarkDomain`, the return spectrum has the pattern of [V], plus a
radial mode of exponent 0; the linearized periodic problem is
nondegenerate. See:

* `Screen`: spin and scaled dynamics calculus;
* `MarkAPI`: Floquet theory, repulsion and uniqueness;
* `VariationAPI`: solving and varying.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray

/-- Scaled Hamiltonian field. A solution z corresponds to a ray by
multiplying its spatial momentum by exp (−κ t). -/
def drive (g : GField) (κ t : ℝ) (z : Phase 3) : Phase 3 :=
  rhs g 0 t z + (0, κ • z.2)

/-- Gram-Schmidt screen conventions near the marked ray (spatial
covector first component strictly negative). Raw transverse vectors:
use Cartesian coordinates, correct last two spatial basis vectors
along first to annul p. -/
def screen (p : X 3) (i : Fin 2) : X 4 :=
  X.cons 0 (X.cons (-p i.succ / p 0) (Pi.single i 1))

def screenW (g : Mat 4) (p : X 3) : X 4 :=
  screen p 1 -
    (g.bil (screen p 0) (screen p 1) / g.bil (screen p 0) (screen p 0)) • screen p 0

def screenY (g : Mat 4) (p : X 3) : X 4 :=
  (Real.sqrt (g.bil (screen p 0) (screen p 0)))⁻¹ • screen p 0

def screenZ (g : Mat 4) (p : X 3) : X 4 :=
  (Real.sqrt (g.bil (screenW g p) (screenW g p)))⁻¹ • screenW g p

/-- Instantaneous angular rate of parallel transport:
−g(Z,DY/dt) = −g(Z,D(screen 0)/dt)/√(..).
The second form avoids differentiating the metric normalization. -/
def spin (g : GField) (t : ℝ) (z : Phase 3) : ℝ :=
  let p := z.2
  let x := event t z
  let v := rhs g 0 t z
  let Y := screen p 0
  let DY := fderiv ℝ (fun q => screen q 0) p v.2 +
    fun i => (christ g x i).bil (X.cons 1 v.1) Y
  (-(g x).bil (screenZ (g x) p) DY) / Real.sqrt ((g x).bil Y Y)

/-- Marked orbit state: periodic validated full phase trajectory z,
two real slow Floquet modes of the scaled equation, and spin corrector.
We work in all six dimensions, retaining the radial neutral mode. -/
abbrev Squad := Phase 3 × (Fin 2 → Phase 3) × ℝ

def Squad.field (g : GField) (v : Rates) (t : ℝ) (a : Squad) : Squad :=
  (drive g v.κ t a.1,
    fun i => fderiv ℝ (drive g v.κ t) a.1 (a.2.1 i) - (v.b i) • (a.2.1 i),
    spin g t a.1 - v.ω)

/-- Rates and profiles. -/
structure Mark where
  v : Rates
  a : ℝ → Squad

def Mark.z (m : Mark) (t : ℝ) : Phase 3 := (m.a t).1
def Mark.slow (m : Mark) (i : Fin 2) (t : ℝ) : Phase 3 := (m.a t).2.1 i
def Mark.angle (m : Mark) (t : ℝ) : ℝ := (m.a t).2.2
def Mark.x (m : Mark) (t : ℝ) : X 4 := event t (m.z t)
def Mark.ray (m : Mark) (t : ℝ) : Phase 3 := dil (Real.exp (-m.v.κ * t)) (m.z t)

/-- Reference Cartesian center of the marked orbit chart. -/
def focus : X 3 := X.cons 0.25 0

structure Rates.Ordered (v : Rates) : Prop where
  pos : 0 < v.b 0
  lt : v.b 0 < v.b 1
  half : v.b 1 < v.κ / 2

/-- Verification and normalization (use at positive period,
for good interior metric near mark). `slope` asks the slow frame to
project nicely onto our last two coordinate axes, with a specified
orientation. -/
structure IsMark (g : GField) (L : ℝ) (m : Mark) : Prop where
  periodic : Function.Periodic m.a L
  deriv : ∀ t, HasDerivAt m.a (Squad.field g m.v t (m.a t)) t
  norm_z : (m.z 0).2 0 = -1
  norm_slow : ∀ i, (m.slow i 0).1 i.succ = 1
  norm_angle : m.angle 0 = 0
  focused : ∀ t, ‖(m.z t).1 - focus‖ < 0.01
  neg : ∀ t, (m.z t).2 0 < 0
  slope : ∀ (i j : Fin 2), j ≠ i → ∀ t,
    |(m.slow i t).1 j.succ| < 0.1 * (m.slow i t).1 i.succ
  ordered : m.v.Ordered

def Rates.α (v : Rates) : X 2 := fun i => v.b i / v.κ

/-- Critical order (for `ell`, the standard scale). -/
def Rates.s (v : Rates) : ℝ := 1/2 + 1/v.κ

/-- Slow rates window (V B2). -/
structure Rates.Good (v : Rates) (α : ℝ) : Prop where
  pos : 0 < v.κ
  small : v.κ < 0.001
  near : ∀ i, |v.α i - α| < α ^ 3
  gap : α ^ 3 / 4 < v.α 1 - v.α 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
