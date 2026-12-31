module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTKMode

/-!
# Positive wall packets

Marking: from radiation profiles in a cell to wall traces, by installation.
The packet results for this transform (in particular single-row and union tubes)
are used in constructing the compensated driven solution and getting its obstruction.
Cf. ADS qpackwall, qecho.

Angular tensor convention as in `Grav.kWall`; wall integral uses true area
and time length 2π.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

abbrev WallFn := KCyl → Matrix (Fin 3) (Fin 3) KC

/-- Hermitian pairing over a wall period. -/
def wwip (f g : WallFn) : KC :=
  ∫ᶻ t in 0..(2*K.pi), ∫ᶻ v, kip (f (t,v)) (g (t,v)) ∂kArea2

def wwnorm (f : WallFn) : K :=
  K.sqrt (wwip f f).re

def wconj (f : WallFn) : WallFn := fun x => (f x).map conj

def wdt (f : WallFn) : WallFn := fun x => difZ (fun t => f (t,x.2)) x.1 1

def wEven (f : WallFn) : Prop := ∀ t v, f (t,-v) = f (t,v)

/-- Positive wall packets. Two rows to allow union tubes. For just one,
one can take s' = s (or the second summand zero). -/
structure MarkTube (q u : K) (p : ℝ) (s s' : RayRow) (f : WallFn) : Prop where
  periodic (t v) {k} : IntK k → f (t+2*K.pi*k,v) = f (t,v)
  parity (t v) : f (t+K.pi,-v) = -f (t,v)
  atf (x) : IsATF x.2.1 (f x)
  tube (i j) : BlendWall q u p s s' (fun x => f x i j)

/-- Positive wall trace after installation. -/
def mark (q u : K) (x : Rad) : WallFn :=
  Grav.kWall (inst q u x)

/-- Small bandwidth compared with cell width; used for the inverse. -/
def ChartSized (u : K) (x : Rad) : Prop :=
  ∃ p U : ℝ, 0 < p ∧ Narrow (10^12 * p) U u ∧ RadBand p x

/-- Positive-part inversion; we extend to conjugate negative packets (returning
zero). This is useful when applying the inverse to a family of phase coefficients
whose decomposition by sign need not itself be given by a liftable cutoff. -/
def markInv (q u : K) (f : WallFn) : Rad :=
  Classical.epsilon fun x => ChartSized u x ∧
    ∃ y, ChartSized u y ∧ mark q u x + wconj (mark q u y) = f

/-- The wall adjoint when it is in the given chart. -/
def markAdj (q u : K) (f : WallFn) : Rad :=
  Classical.epsilon fun x => ChartSized u x ∧
    ∀ y, Pos y → kip2 y (inst q u x) = wwip (Grav.kWall y) f

/-- Drive/response relation used in the packet calculus. Follows from
the flux identity over one period (real drives formed by adding conjugates).
The constant c is `qDrive`.

The increment associated with driving by `a • f` has angular wall trace
`a • r`. We only ask for the identity in case this increment can already
be identified with some positive z by its wall trace. This lets us bootstrap
from the positive-packet mapping property of mark without localizing a
wall adjoint kernel. -/
def DriveMatch (c : ℝ) (f r : WallFn) : Prop :=
  ∀ a : KC, a = 1 ∨ a = KC.I →
    ∀ z, Pos z → Grav.kWall z = a • r →
    ∀ y, Pos y → kip2 y z =
      2 * KC.I * (K.real c : KC) * wwip (Grav.kWall y) (a • f + wconj (a • f))

/-- Coefficient of ∂t³ for packet response in the radiation limit,
`c = qDrive`. -/
def responseCoeff (c : ℝ) : ℝ :=
  2 * c * (4096 * Real.pi^4 / 9)

omit [Zoom] in
theorem responseCoeff_ne_zero {c : ℝ} (h : c ≠ 0) : responseCoeff c ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero h) (by positivity)

/-- Time primitive on anti-periodic fields. -/
def wprim (f : WallFn) : WallFn :=
  fun x => ((-1 : K)/2) • ∫ᶻ t in x.1..(x.1+K.pi), f (t,x.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
