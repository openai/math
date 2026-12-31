module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-!
# The closed-spacetime reduction and its linearization

[V] C1, D. We work in dilation coordinates `x : X 4` off zero; `x 0` is temporal.
`r = len x`. Metric components are *physical* components (periodic under dilation).
The stress variable is r² times a contravariant density; fields are normalized to
have dilation weight zero. Pairing volume is r⁻⁴ dx.

The brightness `b(x,η)`, where η is an **actual** spatial covector, is r² times
the physically transported brightness; homogeneous degree -4 in η.
The launch at x⁰=0 is the square of a quantity β homogeneous degree -2.

Command variables: β, gauge a, cap stress S. Conservation of the cap term
is built in (`Red.cap`); the reference metric, cap inverse and support
condition are specified separately. Setting β to zero includes the vacuum problem.

Fields have total domains; for equalities as functions on all of space, take zero
values at the origin (and for gas fields also at η=0).

For the main equation
`T=0` see also `Solve.Frame` (local variables) and `Reduction.Fill` (equivalence).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open MeasureTheory

abbrev Met := X 4 → Mat 4
abbrev Vec := X 4 → X 4
abbrev GasDir := X 3 → X 3 → ℝ
abbrev Br := X 4 → X 3 → ℝ

abbrev Cmd := GasDir × Vec × Met
abbrev Cmd.β (c : Cmd) := c.1
abbrev Cmd.a (c : Cmd) := c.2.1
abbrev Cmd.S (c : Cmd) := c.2.2

abbrev Cell := Met × Cmd
abbrev Cell.g (c : Cell) := c.1
abbrev Cell.cmd (c : Cell) := c.2
abbrev Cell.β (c : Cell) := c.cmd.β
abbrev Cell.a (c : Cell) := c.cmd.a
abbrev Cell.S (c : Cell) := c.cmd.S

namespace Red

/-- Convert physical covariant stress tensor components to the normalized
contravariant density. -/
def dens (g f : Met) : Met := fun x =>
  ((len x)^2 * Real.sqrt |(g x).det|) • (f x).pull (g x).inv

/-- Einstein tensor as a normalized density. -/
def E (g : Met) : Met := dens g (ein g)

/-- Metric divergence of a (non-renormalized) contravariant density. -/
def div (g f : Met) : Vec := fun x i =>
  (∑ j, pd j f x j i) + ∑ j, ∑ k, christ g x i j k * f x j k

/-- Renormalized divergence. -/
def D (g f : Met) : Vec := fun x =>
  (len x)^3 • div g (fun y => (len y)⁻¹ ^ 2 • f y) x

/-- Formal adjoint on symmetric tensors (Euclidean component pairings). -/
def Z (g : Met) (u : Vec) : Met := fun x =>
  let A := nabla1 g (fun y => (len y)⁻¹ • u y) x
  (-((len x)^2) / 2) • (A + A.tp)

/-- Gauge data. -/
def C (g : Met) : Vec := fun x i => len x * ∑ j, pd j g x j i

/-- Linearize in metric slot. -/
def dE (g h : Met) : Met := fun x =>
  pd () (fun s : ℝ => E (g + s • h) x) 0

def dD (g h f : Met) : Vec := fun x i =>
  let A := pd () (fun s : ℝ => christ (g + s • h) x) 0
  len x * ∑ j, ∑ k, A i j k * f x j k

/-- Divergence difference (new - old), not requiring derivatives on operand. -/
def subD (new old f : Met) : Vec := fun x i =>
  len x * ∑ j, ∑ k, (christ new x i j k - christ old x i j k) * f x j k

/-! ## Gas -/

/-- Radial window on momenta, normalized to have L²(dlog ρ) norm one. -/
def window : ℝ → ℝ := Classical.epsilon fun w =>
  ContDiff ℝ (↑(⊤ : ℕ∞)) w ∧
  (∀ r, w r ≠ 0 → r ∈ Set.Ioo 1 2) ∧
  (∫ r : ℝ, w r ^ 2 / r) = 1

def shell (p : X 3) : ℝ := window (len p) ^ 2

def kernel (g : Mat 4) (p : X 3) : Mat 4 :=
  let v := Ray.vel g 0 p
  fun i j => v i * v j / v 0

/-- Moment cofactor simplifies in physical coordinates: the square root of the
determinant in the cone measure cancels with the density normalization. -/
def mom (g : Met) (b : Br) : Met := fun x =>
  ∫ p : X 3, (shell p * b x p) • kernel (g x) p

def dmom (g h : Met) (b : Br) : Met := fun x =>
  pd () (fun s : ℝ => mom (g + s • h) b x) 0

def wind (g : Met) (x : X 4) (p : X 3) : X 4 × X 3 :=
  let a := Ray.rhs g 0 (x 0) (x.tail, p)
  (X.cons 1 a.1, a.2)

open Classical in
/-- Transport, normalized. -/
def tr (g : Met) (b : Br) : Br := fun x p =>
  if p = 0 then 0 else
  (len x)^3 * fderiv ℝ (fun z : X 4 × X 3 => (len z.1)⁻¹ ^ 2 * b z.1 z.2)
    (x, p) (wind g x p)

def dtr (g h : Met) (b : Br) : Br := fun x p =>
  pd () (fun s : ℝ => tr (g + s • h) b x p) 0

/-- Brightness regularity and normalization common to data on the launch
plane and fields on spacetime. -/
structure Gas {d : ℕ} (w : ℕ) (b : X d → X 3 → ℝ) : Prop where
  zeroX (p) : b 0 p = 0
  zeroP (x) : b x 0 = 0
  hom (x p) (t : ℝ) : 0 < t → b x (t • p) = t⁻¹ ^ w * b x p
  reg (x p) : x ≠ 0 → p ≠ 0 → CAt 1 (Function.uncurry b) (x, p)
  bound : ∃ C : ℝ, ∀ x p, len p = 1 → |b x p| ≤ C

def initial (b : Br) : GasDir := fun x => b (X.cons 0 x)

open Classical in
/-- Solve transport with launch value and source. -/
def trSolve (g : Met) (l : GasDir) (src : Br) : Br :=
  if l = 0 ∧ src = 0 then 0 else
  Classical.epsilon fun b => Gas 4 b ∧ initial b = l ∧ tr g b = src

def bright (c : Cell) : Br :=
  trSolve c.g (fun x p => c.β x p ^ 2) 0

/-- Gas stress for the command and metric. -/
def G (c : Cell) : Met := mom c.g (bright c)

def dbright (c h : Cell) : Br :=
  trSolve c.g (fun x p => 2 * c.β x p * h.β x p) (-dtr c.g h.g (bright c))

def dG (c h : Cell) : Met :=
  dmom c.g h.g (bright c) + mom c.g (dbright c h)

/-! ## Gauge and cap choices -/

/-- Reference metric; cap inverse B will satisfy `D ref (B f)=f` and preserve
support in `cone a`, for some a. -/
structure Ref where
  g : Met
  B : Vec → Met

/-- Closed circular cone, including its vertex. -/
def cone (a : ℝ) : Set (X 4) := {x | a * len x ≤ x 0}

def project (r : Ref) (f : Met) : Met :=
  f - r.B (D r.g f)

/-- Neumann series for a change of connection in the cap term. -/
def shift (r : Ref) (g f : Met) : Met := fun x =>
  ∑' n : ℕ, (fun u => -r.B (subD g r.g u))^[n] f x

/-- Corrected cap stress: preserves projected command while imposing conservation. -/
def cap (r : Ref) (c : Cell) : Met := shift r c.g (project r c.S)

def dcap (r : Ref) (c h : Cell) : Met :=
  shift r c.g (project r h.S - r.B (dD c.g h.g (cap r c)))

/-! ## Residual and linearization -/

/-- Reduced system: physical equation plus gauge term. -/
def T (r : Ref) (c : Cell) : Met :=
  E c.g - G c - cap r c + Z r.g (C c.g - c.a)

def dT (r : Ref) (c h : Cell) : Met :=
  dE c.g h.g - dG c h - dcap r c h + Z r.g (C h.g - h.a)

end Red

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
