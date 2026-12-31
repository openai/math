module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.ThirdPacketLimit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.FifthLineDamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Cx
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc

/-!
# The quadratic packets: definitions

Real phases with Jacobi curvature, on an aligned ray with no spatial
caustic. Internal file.

`B : Route` for the nominal geometry. Our packets are fields
given by this geometry plus a profile. Symbol action on such fields
corresponds to `act` on profiles, time differentiation to `diff`.
We also define the solution operator for positive branch propagation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

section

variable {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Duhamel operator. -/
def advance (A : ℝ → F →L[ℝ] F) (s : ℝ) (i : E → F)
    (g : ℝ × E → F) (z : ℝ × E) : F :=
  Ode.prop A s z.1 (i z.2) + ∫ t in s..z.1, Ode.prop A t z.1 (g (t, z.2))

/-- Picard limit for a sequence of profiles, first increment of
growth at most `m` and gaining at least `d` per step. -/
def finish (K : Scale) [Cur] {ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Finite ι] [CompleteSpace F]
    (m d : ℝ) (f : ℕ → ℝ × E → F) : ℝ × E → F :=
  K.recon (fun z => K.iterLim (fun j => m - d * j) (fun j => f j z))

end

open PS Packet ER
open scoped Matrix.Norms.Elementwise

/-- Nominal geometry of a flight. -/
structure Route where
  g : Glass
  center : ℝ → Z3
  R : ℝ → Mat 3
  S : ℝ → Mat 3

/-- Space-time points comoving with the ray. -/
abbrev ZY := ℝ × X 3
abbrev Vec (ι : Type) := ι → ℂ
abbrev BV := Vec BIndex
abbrev Pol := Vec (Fin 2)
abbrev PlaneV (ι : Type) := X 3 → Vec ι
abbrev Profile (ι : Type) := ZY → Vec ι

def osc (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

variable {ι κ : Type}

def timed (t : ℝ) (w : Z3) : Z4 := (X.cons t w.1, w.2)

/-- Restrict a symbol to a time slice. -/
def slice {E : Type} (a : Z4 → E) (t : ℝ) : Z3 → E := fun w => a (timed t w)

/-- Restrict a profile to a time slice. -/
def part {E : Type} (f : ZY → E) (t : ℝ) : X 3 → E := fun y => f (t, y)

section
open VacuumCollapse.Extensions
attribute [-instance] instTopologicalSpaceMatrix -- use norm topology as in Ground

/-- Action of a real matrix on complex vectors. -/
def rowsL [Fintype ι] [Fintype κ] : Matrix ι κ ℝ →L[ℝ] Vec κ →L[ℝ] Vec ι :=
  Matrix.mulVecRealCLM.comp cxL

end

namespace Route

variable (B : Route)

/-- Linearized position. -/
def x (z : ZY) : X 3 := (B.center z.1).1 + (B.R z.1).mv z.2

/-- Linearized momentum. -/
def p (z : ZY) : X 3 := (B.center z.1).2 + (B.S z.1).mv z.2

/-- Node where we sample the symbol. -/
def node (t : ℝ) (y : X 3) : Z3 := (B.x (t, y), B.p (t, y))

/-- Cartesian spacetime point. -/
def pt (z : ZY) : X 4 := X.cons z.1 (B.x z)

def label (t : ℝ) (x : X 3) : X 3 := (B.R t).inv.mv (x - (B.center t).1)

/-- Formal inverse to `pt`. -/
def here (x : X 4) : ZY := (x 0, B.label (x 0) (X.tail x))

def pole (t : ℝ) : Z4 := (Ray.event t (B.center t), (B.center t).2)

/-- Real phase at `pt z`. Under the geometry assumptions:
time derivative at fixed spatial point `τ z`;
spatial derivative `p z`; `χ` gives its quadratic part. -/
def Φ (z : ZY) : ℝ :=
  ((B.center z.1).2 + (1/2 : ℝ) • (B.S z.1).mv z.2) ⬝ᵥ (B.R z.1).mv z.2

def χ (t : ℝ) (v : X 3) : ℝ :=
  ((B.S t).mv ((B.R t).inv.mv v) ⬝ᵥ v) / 2

def dx (z : ZY) : X 3 := deriv (fun t => B.x (t, z.2)) z.1

def τ (z : ZY) : ℝ :=
  deriv (fun t => B.Φ (t, z.2)) z.1 - B.p z ⬝ᵥ B.dx z

/-- Correction for spatial dispersion. -/
def jacAmp (t : ℝ) : ℝ := (Real.sqrt |(B.R t).det|)⁻¹
def rate (t : ℝ) : ℝ := deriv B.jacAmp t / B.jacAmp t

/-- Leading matrix at center; `A` is its action on profiles. -/
def M : ℝ → Matrix BIndex BIndex ℝ := B.g.central B.pole

def A (t : ℝ) : BV →L[ℝ] BV := rowsL (B.M t)

/-- Time tangent at fixed spatial point. -/
def timeDir (w : ZY) : ZY := (1, -(B.R w.1).inv.mv (B.dx w))

def loss (w : ZY) : ℂ := ((1 + B.rate w.1 : ℝ) : ℂ) + Complex.I * B.τ w

/-- The differential corresponding to ∂t at fixed Cartesian coordinates. -/
def diff [Fintype ι] (u : Profile ι) (w : ZY) : Vec ι :=
  fderiv ℝ u w (B.timeDir w) + B.loss w • u w

variable [Epoch] [Cur]

def amplitude (t : ℝ) : ℝ :=
  K.val ^ (q / 2) * Real.exp t * B.jacAmp t

/-- Associated field on a slice. -/
def out (t : ℝ) (u : X 3 → Vec ι) (x : X 3) : Vec ι :=
  let y := B.label t x
  (B.amplitude t * osc (B.Φ (t, y))) • u y

def field (u : ZY → Vec ι) (x : X 4) : Vec ι :=
  B.out (x 0) (part u (x 0)) (X.tail x)

/-- Input envelope for the stencil, at a specified spatial center. -/
def pad (t : ℝ) (f : X 3 → Vec ι) (x : X 3) (w : Z3) : Vec ι :=
  osc (B.χ t (w.1 - x)) • f (B.label t w.1)

/-- Symbol action on profiles on a slice. -/
def T [Fintype κ] (t : ℝ) (a : Z3 → Matrix ι κ ℂ)
    (u : X 3 → Vec κ) (y : X 3) : Vec ι :=
  qScope.plan.prod 1 a (B.pad t u (B.x (t, y))) (B.node t y)

/-- `T` on each slice. -/
def act [Fintype κ] (a : Symbol ι κ) (u : ZY → Vec κ) (z : ZY) : Vec ι :=
  B.T z.1 (slice a z.1) (part u z.1) z.2

def defect [Fintype ι] (a : Symbol ι ι) (u : Profile ι) (w : ZY) : Vec ι :=
  B.diff u w - B.act a u w

/-- Operator remaining after pulling out the leading `∂t - A`. -/
def error (G : Glass) (u : Profile BIndex) (w : ZY) : BV :=
  pd (.inl ()) u w - B.defect (qScope.gen G 1) u w - B.A w.1 (u w)

def iter (G : Glass) (s : ℝ) (i : PlaneV BIndex) : ℕ → Profile BIndex
  | 0 => 0
  | n + 1 => advance B.A s i (B.error G (iter G s i n))

/-- Picard solution in powers of `defect (gen G) u ≈ 0`. We allow input
cost through `100000`. Here and below `G` can differ from the nominal
`B.g`. See `solve` in `Motion`. -/
def solve (G : Glass) (s : ℝ) (i : X 3 → BV) : ZY → BV :=
  finish K 100000 (0.10 * q) (B.iter G s i)

/-- Lifting to a (complex) wave. -/
def tensor (G : Glass) (u : ZY → BV) : X 4 → Vec IdS :=
  B.field (B.act (qScope.lift G 1) u)

end Route

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
