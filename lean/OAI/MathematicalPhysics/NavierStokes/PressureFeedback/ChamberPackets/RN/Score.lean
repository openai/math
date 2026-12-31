module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Propel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RoughThermalInverse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Manifest


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN

open VX Set Chamber
open scoped FastNormed FastVector FastPacket

variable {p : CostBounds}

/-- Nominal setting with geometric credentials for both parametrix
steps, and accurate motion test on the work labels. -/
structure Stage (s : Schedule) (c : Camera p) (f : Staff) : Prop
    extends Model s c f, Staff.Primed f c where
  det (t) {x} : x ∈ c.work → |(f.F₀ t x).det - 1| ≤ (p.big 5000)⁻¹
  residual {t x} : t ∈ s.I → x ∈ c.work →
    ‖s.H t (f.Y₀ t x) + vortex (f.Y₀ t) f.launch x - f.Yt₀ t x‖ ≤ (p.big 5000)⁻¹

/-- Slot for rigorous readout, beyond the charge price alone.
There is space afterward for another Euler return. -/
def desk : Slot := ⟨1, 0.70⟩

/-- The momentum meets the inviscid equation to within
a priced residual, also gives cargo data with a proxy wind
when the launch impulse is supported in the active area. -/
structure Rigorous (s : Schedule) (c : Camera p) (f : Staff)
    (W : ℝ) (π : R3 → R3) (h wind m : Wind) : Prop where
  compact : c.wall.In 0 m
  price : Ball c 200 desk m (p.a 918)
  residual : Ball c 200 desk
    (m - (fun _ => π) - prim s.a s.b (Cargo.drive f h m)) (W ^ 100)⁻¹
  loaded : Function.support π ⊆ c.e '' Cargo.cabins c 1 →
    Cargo.Loaded c f W π wind m

/-- Price for the unit readout, before comparing to an ideal cargo. -/
def Tags (s : Schedule) (f : Staff) (W : ℝ) (m : Wind) (r : Report) : Prop :=
  ∀ t ∈ s.I, ∀ y, ‖r.u t (r.Z t y) - Cargo.place f m t y‖ ≤ voucherError W

/-- Receipt for a coarse invocation. Its sharp reading may
be requested *after* the movie is fixed. -/
structure Receipt (s : Schedule) (c : Camera p) (f : Staff)
    (W : ℝ) (l : Loadout) (R : Entry.Register) (d : Start) (n : Movie) : Prop where
  coarse : Revealed p s W l n
  begins : d.Of s n
  tails : Tails s c f n
  sharpen {r : ℝ} {wind : Wind} {π : R3 → R3} :
    |r| ≤ p.a 856 → Breeze s c f W (r • l.A₁) wind →
    Entry.Hand c W (r • R.first) π →
    ∃ m report, Rigorous s c f W π (r • l.A₁).H wind m ∧
      Filed p s W (r • n.w₁) report ∧ Tags s f W m report

/-- The output guarantee for the rough chamber solve.
Assume the stage and momentum coercivity. Given eligible loads,
good launch registration and matching physical launches, the
exact solution exists with coarse, tail and sharp conclusions. -/
class SolverLaw (p : CostBounds) : Prop where
  receipt {s} {c : Camera p} {f W l} {R : Entry.Register} {d : Start}
      (stage : Stage s c f) (coerces : Cargo.Coerces c f)
      (eligible : Eligible s c f W l)
      (good : R.Good c W f.launch s.L d) :
    ∃ n, Receipt s c f W l R d n

export SolverLaw (receipt)

class SolverLawTheory : Prop where
  provided : Provided SolverLaw

/-! ## Preview seam

The preview is the output of our approximate parcel solve (Paper III
RB–RN) and the input to an ordinary high-regularity PDE validation.
This is **before** periodization and in labels. At this stage bounds
are mostly crude; errors are allowed at a small exponential price
through fixed orders.

We use common approximate trajectories $X$ (for base, linear and
quadratic evolutions). We incur a derivative loss in passing from
one order of variation to the next, so it is important that we need
only two. Recall the convention of second coefficient.
-/

export FieldOps (Film dx)

abbrev Scalar := Film ℝ
abbrev Tensor := Film (Mat 3 3)

/-! ### Some notation on label fields

Fixed label space for the dynamics; operators such as `rot`
below are spatial. We use arithmetic (`+`, `•`, etc.) on
these spacetime fields for algebra and budgeting.
Keep notation such as `act` (i.e., `applyTo` for vectors)
monomorphic for easy elaboration.
-/

def rot (u : Wind) : Wind := fun t => curl (u t)
def act (F : Tensor) (u : Wind) : Wind := fun t x => F t x (u t x)
def wedge (u v : Wind) : Wind := fun t x => cross (u t x) (v t x)

scoped infixr:73 " ⊡ " => act
scoped infixl:69 " ⋏₃ " => wedge

def tr (F : Tensor) : Tensor := fun t x => transp (F t x)
def adj (F : Tensor) : Tensor := fun t x => adjug (F t x)
/-- Inverse matrix field (not inverse transpose). -/
def invT (F : Tensor) : Tensor := fun t x => (F t x).inverse
def dets (F : Tensor) : Scalar := fun t x => (F t x).det

def basisV (i : Fin 3) : Wind := fun _ _ => unitVec i

/-- Curl using a frame of physical directions expressed in labels. -/
def curlFrame (G : Tensor) (u : Wind) : Wind :=
  ∑ i, basisV i ⋏₃ dx u ⊡ G ⊡ basisV i

/-! ### Dynamics

In addition to the reference $Y_0$ we have approximate positions
$X$. All carried vorticities are specified by their label 2-forms.
We use velocity fields on labels in physical vector components.
We clamp the loads at the endpoints for definitions outside the
playing interval. Think $X$ diffeomorphism.
-/

def density (X : Wind) : Scalar := (dets (dx X))⁻¹

/-- Physical vorticity if `ρ = density X`. -/
def body (X : Wind) (ρ : Scalar) (η : Wind) : Wind := ρ • (dx X ⊡ η)

/-- Pullback of the curl 1-form for the diffusion current, using a specified value
for the density in the body formula. -/
def tension (X : Wind) (ρ : Scalar) (η : Wind) : Wind :=
  tr (dx X) ⊡ curlFrame (invT (dx X)) (body X ρ η)

def vortexX (X η : Wind) : Wind := fun t => vortex (X t) (η t)

/-- Pullback of $u\times\omega(η)$. -/
def drive (X u η : Wind) : Wind := adj (dx X) ⊡ u ⋏₃ (density X • η)

variable (s : Schedule)

def speed (A : Load) : Scalar := fun t _ => A.σ (clip s.a s.b t)
def visc (A : Load) : Scalar := fun t _ => A.ν (clip s.a s.b t)

/-- Velocity in physical components. -/
def velocity (X η : Wind) (A : Load) : Wind :=
  (fun t x => A.H (clip s.a s.b t) (X t x)) + speed s A • vortexX X η

def velocity₁ (X η : Wind) (A B : Load) (θ : Wind) : Wind :=
  velocity s X η B + speed s A • vortexX X θ

def velocity₂ (X η : Wind) (l : Loadout) (θ φ : Wind) : Wind :=
  velocity₁ s X η l.A l.A₂ φ + speed s l.A₁ • vortexX X θ

def diffuse (X : Wind) (A : Load) (θ : Wind) : Wind :=
  visc s A • tension X (density X) θ

/-- Base current with frozen density. -/
def flux (X η : Wind) (A : Load) : Wind :=
  -(visc s A • tension X (fun _ => density X s.a) η)

/-- Current for first variation. -/
def flux₁ (X η : Wind) (A B : Load) (θ : Wind) : Wind :=
  (drive X (velocity₁ s X η A B θ) η - diffuse s X B η)
    - diffuse s X A θ

/-- Current for second coefficient. -/
def flux₂ (X η : Wind) (l : Loadout) (θ φ : Wind) : Wind :=
  (drive X (velocity₂ s X η l θ φ) η +
    ((drive X (velocity₁ s X η l.A l.A₁ θ) θ - diffuse s X l.A₁ θ)
      - diffuse s X l.A₂ η))
    - diffuse s X l.A φ

/-! ### The preview -/

def budget (p : CostBounds) := p.big 928.6
def error (p : CostBounds) := (p.x 1.121)⁻¹
def discount (W : ℝ) := (W ^ 150)⁻¹

/-- Regularity cost through more orders than we will need for energy. -/
def Cheap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → R3 → E) (A : ℝ) : Prop :=
  ∀ t, JetBoundOn 120 1 1 (u t) univ A

variable (c : Camera p) (f : Staff)

/-- Budget and localization of an approximate player. -/
structure Role (u : Wind) : Prop where
  good : Good u
  compact : c.wall.In 1 u
  cost : Cheap u (budget p)

/-- Current equation with small compact error inside curl. -/
structure Evolves (J : Set ℝ) (η j : Wind) : Prop extends Role c η where
  closed (t) : coordDivergence (η t) = 0
  solves : ∃ e : Wind, Good e ∧ c.wall.In 1 e ∧ Cheap e (error p) ∧ HasDtR η (rot (j + e)) J

/-- Preview at first order (also used for sharp and restart calls). -/
def First (J : Set ℝ) (X η : Wind) (A B : Load) (θ : Wind) : Prop :=
  Evolves c J θ (flux₁ s X η A B θ)

/-- Approximate trajectories on inner wall. -/
def Trajectories (X v : Wind) : Prop :=
  ∃ Xdot : Wind, Good Xdot ∧ HasDtR X Xdot s.I ∧
    ∀ t, JetBoundOn 120 1 1 ((Xdot - v) t) (Metric.ball 0 (1.70 * c.radius)) (error p)

/-- The positions used for the previews. Move little from nominal. -/
structure Fixtures (W : ℝ) (X : Wind) : Prop where
  moves : Moves X
  here : c.wall.Here (X - f.Y₀)
  displacement (t) : JetBoundOn 1 1 1 ((X - f.Y₀) t) univ (discount W)
  cost : Cheap (X - f.Y₀) (budget p)

/-- Preview at base order. -/
structure Base (W : ℝ) (A : Load) (X η : Wind) : Prop where
  fixtures : Fixtures c f W X
  close (t x) : ‖η t x - f.launch x‖ ≤ discount W
  trajectories : Trajectories s c X (velocity s X η A)
  evolves : Evolves c s.I η (flux s X η A)

/-- If a first preview reaches a very small value, then its free
continuation (new preview with incident variation set to zero)
can be made with a power saving on the preview budget. -/
def Recovers (X η : Wind) (A : Load) (θ : Wind) : Prop :=
  ∀ d ∈ s.I, ∀ τ ∈ Icc (p.x 0.0000001)⁻¹ (p.big 928.7)⁻¹,
    (∀ x, ‖θ d x‖ ≤ τ ^ (0.5 : ℝ)) →
    ∃ θ', First s c (Icc d s.b) X η A 0 θ' ∧ θ' d = θ d ∧
      Cheap θ' (budget p * τ ^ (1e-18 : ℝ))

/-- Coarse preview, before periodization or fine comparison. -/
structure Preview (W : ℝ) (l : Loadout) (X η θ φ : Wind) : Prop where
  base : Base s c f W l.A X η
  first : First s c s.I X η l.A l.A₁ θ
  second : Evolves c s.I φ (flux₂ s X η l θ φ)
  recovers : Recovers s c X η l.A θ

/-- Initialization on compact registered data. -/
structure Opens (R : Entry.Register) (X η θ φ : Wind) : Prop where
  pos : X s.a = R.X
  base : η s.a = R.ξ
  first : θ s.a = R.first
  second : φ s.a = (2 : ℝ)⁻¹ • R.second

/-- Approximate vorticity has compact model momentum `m` through a
discount. It is important that $q$ need not be small in one derivative. -/
structure Expresses (W : ℝ) (θ m : Wind) : Prop where
  role : Role c m
  size (t x) : ‖m t x‖ ≤ p.a 918
  peak (t x) : ‖θ t x‖ ≤ p.V * p.a 930
  split : ∃ g q : Wind, Role c (m + q) ∧ θ = g + rot (m + q) ∧
    (∀ t x, ‖g t x‖ ≤ discount W) ∧ (∀ t x, ‖q t x‖ ≤ discount W)

end PressureFeedback.ChamberPackets.RN

end

end OAI.MathematicalPhysics.NavierStokes
