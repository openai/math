module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.WakeContractionBudgets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Integral
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Edge


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion.Jac

open Analysis.AsymptoticField Set TrigonometricField Motion
open scoped FastPack

variable [Scale]

/-! ## Physical variations -/

/-- Reference fields. `Y` is squared radius over two, `Z` subtracts
the static reference area, and `pz,pa` give both components of the
pressure differential on this radius. For convenience we include
the fields

    h = D Z / (2Y),    r = D² Z / (2Y) − h² − v²

with D the material derivative, v angular velocity.
Thus r denotes reduced radial acceleration (acceleration divided by radius,
except using Z to ignore the static taper). -/
structure Base where
  l : Motion
  (Y Z pz pa : PhysY)
  (h r : PhysQ)

abbrev pull : PhysY →L[𝓒] PhysQ := TrigonometricField.fst
abbrev sumQ : PhysQ →L[𝓒] PhysY := qBand.integ qBand.lo qBand.hi

namespace Base
variable (b : Base)

def C : PhysQ := 2 * pull b.Y
def z : PhysQ := pull b.Z

/-- Also imposed when linearizing along Engine paths. -/
structure Eqns : Prop where
  radial : b.C * b.h = b.l.D b.z
  curvature : b.C * (b.r + b.h ^ 2 + b.l.v ^ 2) = b.l.D (b.l.D b.z)
  axial : b.l.D b.l.u + pull b.pz + b.r * dz b.z = 0
  angular : b.l.D (b.C * b.l.v) + pull b.pa + b.r * da b.z = 0

structure OK : Prop extends b.Eqns where
  C_small : ‖b.C - 1‖ < 1
  slope : ‖dz b.z‖ < 1
  boundary : ∀ x ∈ physY.dom, b.l.m (x, qBand.lo) = 0 ∧ b.l.m (x, qBand.hi) = 0

end Base

/-- First variations of the same fields. Area perturbation `Y` is the
same for actual and subtracted area. -/
structure Change where
  l : Motion
  (Y pz pa : PhysY)
  (h r : PhysQ)

/-- Early times and upstream. -/
def head {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] : Set X :=
  {x | Early (Frame.t x) ∨ Frame.z x ∈ front}

abbrev Gone (f : PhysQ) := ZeroOn head f
abbrev Quiet (f : PhysY) := ZeroOn head f

namespace Change
variable (c : Change)

def area : PhysQ := pull c.Y

variable (b : Base)

/-- Output variations: mass, flux, minus the pressure increment density. -/
def n : PhysY := sumQ c.l.m

def j : PhysY := sumQ (c.l.m * b.l.u + b.l.m * c.l.u)

def bend : PhysY := sumQ (c.l.m * b.r + b.l.m * c.r)

/-- Linearized system. -/
structure OK : Prop where
  radial :
    2 * c.area * b.h + b.C * c.h = along c.l.vel b.z + b.l.D c.area
  curvature :
    2 * c.area * (b.r + b.h ^ 2 + b.l.v ^ 2) +
      b.C * (c.r + 2 * b.h * c.h + 2 * b.l.v * c.l.v) =
    along c.l.vel (b.l.D b.z) + b.l.D (along c.l.vel b.z + b.l.D c.area)
  axial :
    (along c.l.vel b.l.u + b.l.D c.l.u) + pull c.pz +
      (c.r * dz b.z + b.r * dz c.area) = 0
  angular :
    (along c.l.vel (b.C * b.l.v) + b.l.D (2 * c.area * b.l.v + b.C * c.l.v)) + pull c.pa +
      (c.r * da b.z + b.r * da c.area) = 0
  quietY : Quiet c.Y
  quietZ : Quiet c.pz
  quietA : Quiet c.pa

end Change

/-- A displacement inducing the variation. -/
structure Shift (b : Base) (c : Change) (ξ : Arrow) : Prop where
  bracket : b.l.bracket ξ = c.l.vel
  mass : c.l.m + ∑ i, pde i (b.l.m * ξ i) = 0
  gone (i) : Gone (ξ i)

/-! ### Reference slow in the wake -/

def macroWake : Set BandPt := {x ∈ ySlab.dom | Bs / 4 < x.1.2}

/-- Agreement on the wake with an axisymmetric slow field. -/
structure AsSlow (f : PhysY) (g : BandPt → 𝓒) (r : ℝ) : Prop where
  reg : RegularOn g ySlab.dom
  jet : ∀ x ∈ macroWake, JetBound macroCap g x r
  eq : ∀ x ∈ physY.dom, Bs / 4 < Frame.z x → f x = g (deckY.base x)

/-- Additionally time-independent at startup (for extension before tile). -/
def Slow (f : PhysY) (r : ℝ) : Prop :=
  ∃ g, AsSlow f g r ∧ ∀ x ∈ macroWake, Early x.1.1 →
    g x = g ((Time.start, x.1.2), x.2)

structure Base.Slow (b : Base) : Prop where
  area : Jac.Slow (2 * b.Y - 1) ‖hM‖
  Z : Jac.Slow b.Z ‖hM‖
  pz : Jac.Slow b.pz (‖sig‖ * ‖hM‖)
  pa : ∀ x ∈ physY.dom, Bs / 4 < Frame.z x → b.pa x = 0
  total : ∃ g, AsSlow (sumQ b.l.m) g (Real.exp (-0.2))

/-! ## Chart hypotheses and moment response -/

open Bridge

def prime (k : Chart) (p : Ray.Pt) : BandPt :=
  ((k.time p, p.z - p.d), p.y)

/-- Reference-ray hypotheses. Besides what is needed to bound the
retarded kernels, we need modesty of the physical velocities,
and the comparison with spin weight at earlier points on the rays. -/
structure ChartOK (i : Bank) (l : Motion) (k : Chart) : Prop where
  good : k.Good
  dens : EqOn k.dens l.m physQ.dom
  vel (x) (hx : x ∈ k.seen) : ∃ u v w : 𝓡,
    k.vel x = (((((1, u), v), 0), 0), w) ∧ l.u x = u ∧ l.v x = v ∧ l.w x = w
  primeMap : ∀ p ∈ k.active, PositiveOrderJetBound (Bridge.cap p) (prime k) p macroCap
  u_mod : k.Modest l.u (fun _ => 1)
  v_mod : k.Modest l.v (fun p => k.spin p.1)
  compare (a) : ∀ p ∈ k.active,
    Real.exp (-0.2101) * k.eff a p ≤ ‖wt i a (prime k p).1‖ ∧
    ‖wt i a (prime k p).1‖ ≤ Real.exp 0.12 * k.eff a p

variable (i : Bank) (a : ℤ) (d : ℚ)

structure Forcing (c : Change) (M : ℝ) : Prop where
  pos : 0 < M
  pairY : Pair a d c.Y
  pairZ : Pair a d c.pz
  pairA : Pair a d c.pa
  area (e) : Grade .plus i a (order a) (extract a d c.Y e) M
  axial (e) : Plus (extract a d c.pz e) (premium * M)
  angular (e) : Plus (extract a d c.pa e) (premium * M)

def reduce (f : BandPt → 𝓒) :=
  if a = 0 then dirDerivWithin univ ((0, 1), 0) f else f

structure Response (b : Base) (c : Change) (M : ℝ) : Prop where
  pairMass : Pair a d c.n
  pairFlux : Pair a d (c.j b)
  pairBend : Pair a d (c.bend b)
  mass (e) : Grade .minus i a (order a) (extract a d c.n e) M
  flux (ha : a = 0) (e) : Grade .minus i a (order a) (extract a d (c.j b) e) M
  bend (e) : Minus (reduce a (extract a d (c.bend b) e)) (premium * M)

end HarmonicTransfer.BroadInversion.Jac

end

end OAI.MathematicalPhysics.NavierStokes
