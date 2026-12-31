module

public import OAI.Analysis.AsymptoticField.Sequence
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition
public import OAI.Analysis.Calculus.RightDerivative.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.FieldOps
public import OAI.Analysis.VectorCalculus.DifferentialForms
public import OAI.Analysis.PotentialTheory.BiotSavart.NewtonianKernel
public import OAI.Analysis.Calculus.JetBounds.Special
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Filter Set Analysis.AsymptoticField Function
open scoped ContDiff FastNormed FastVector

/-! ## Real budgets -/

/-- Price index. -/
inductive Note where
  | L
  | low (q : ℚ)
  | a (q : ℚ)
  | small (q : ℚ)
  | V
  | big (q : ℚ)
  | x (q : ℚ)

/-- Abstract prices. -/
structure CostBounds where
  cost : Note → ℝ

attribute [class] CostBounds

namespace CostBounds

variable (p : CostBounds)

/-- log V. -/
abbrev L := p.cost .L

/-- T^S(q). -/
abbrev low (q) := p.cost (.low q)

/-- T^B(q). -/
abbrev a (q) := p.cost (.a q)

/-- V^S(q). -/
abbrev small (q) := p.cost (.small q)

/-- T^B(1000). -/
abbrev V := p.cost .V

/-- V^B(q). -/
abbrev big (q) := p.cost (.big q)

/-- exp(S^q). -/
abbrev x (q) := p.cost (.x q)

/-- Viscosity parameter. -/
abbrev ν := p.V⁻¹ ^ 2

abbrev S := p.a 700
abbrev κ := p.a 800
abbrev G := p.a 900

/-- Number of derivatives for band control. -/
def T : ℕ := ⌈p.S ^ 500⌉₊

/-- Probe cutoff. -/
def M : ℕ := ⌈p.S ^ (1.22 : ℝ)⌉₊

/-- Picard count. -/
def N : ℕ := ⌈p.S ^ (1.18 : ℝ)⌉₊

/-- Number of outer residual corrections. -/
def I : ℕ := ⌈p.S ^ (1.123 : ℝ)⌉₊

end CostBounds

namespace Note

/-- We only require separation on a fixed finite (though large) set of indices. -/
def lit (q : ℚ) : Bool :=
  decide (q.num.natAbs ≤ 10 ^ 100 ∧ q.den ≤ 10 ^ 100)

/-- Which prices get separation. -/
def valid : Note → Bool
  | .L | .V => true
  | .low q | .a q | .small q => lit q && decide (q < 1000)
  | .big q => lit q
  | .x q => lit q && decide (0 < q)

def key : Note → ℕ
  | .L => 0
  | .low _ => 1
  | .a _ => 2
  | .small _ => 3
  | .V => 4
  | .big _ => 5
  | .x _ => 6

def index : Note → ℚ
  | .L | .V => 0
  | .low q | .small q => -q
  | .a q | .big q | .x q => q

/-- Strict order used to compare valid prices. -/
def before (m n : Note) : Bool :=
  decide (m.key < n.key) || (decide (m.key = n.key) && decide (m.index < n.index))

end Note

/-- Standard separation requirements for raw calculations. -/
class CostBounds.Ready (p : CostBounds) : Prop where
  log_V : Real.log p.V = p.L
  x_eq (q : ℚ) : p.x q = Real.exp (p.S ^ (q : ℝ))
  high (n) : n.valid → 2 ^ (10 ^ 30 : ℕ) ≤ p.cost n
  higher (m n) : m.valid → n.valid → m.before n → p.cost m ^ (10 ^ 30 : ℕ) ≤ p.cost n

/-- Read prices given the power scale. -/
@[implicit_reducible] def CostBounds.priced [e : Params] (price : ℝ → ℝ) : CostBounds :=
  let v := price (e.B 1000)
  ⟨fun
    | .L => Real.log v
    | .low q => price (e.S q)
    | .a q => price (e.B q)
    | .small q => price (e.B 1000 * e.S q)
    | .V => v
    | .big q => price (e.B 1000 * e.B q)
    | .x q => Real.exp ((price (e.B 700)) ^ (q : ℝ))⟩

/-- Actual prices in the asymptotic regime. -/
@[implicit_reducible] def bills [e : Params] [Scale] : RepresentativeSequence CostBounds := fun i =>
  .priced fun x => scalePower x i

/-- A set of numerical propositions is available in our asymptotic regime. -/
abbrev Provided (P : CostBounds → Prop) : Prop :=
  ∀ᶠ e in separated, ∀ [Scale], Ev i, P (@bills e _ i)

/-! ## Smooth spatial fields, including time dependence -/

section

variable {E F : Type*}

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Qualitative regularity of a time-dependent field. Spatially smooth;
all spatial derivatives bounded on spatial compacta uniformly in time;
right continuous in time. -/
structure Good (f : ℝ → E → F) : Prop where
  smooth (t : ℝ) : ContDiff ℝ ∞ (f t)
  bdd (n : ℕ) (K : Set E) : IsCompact K → ∃ M, ∀ t x, x ∈ K → ‖iteratedFDeriv ℝ n (f t) x‖ ≤ M
  rc (x : E) (t : ℝ) : ContinuousWithinAt (fun s => f s x) (Ici t) t

end

def gate [Zero E] (a : ℝ) (f : ℝ → E) (t : ℝ) : E := if a ≤ t then f t else 0

/-- Take value at launch; extend constantly forward, zero before. -/
def step [Zero E] (a : ℝ) (f : ℝ → E) : ℝ → E := gate a (fun _ => f a)

def clip (a b t : ℝ) : ℝ := max a (min t b)

/-- Time primitive from launch to clamped time. -/
def prim [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : ℝ) (f : ℝ → E → F)
    (t : ℝ) (x : E) : F :=
  ∫ s in a..clip a b t, f s x

end

/-!
## Field transformations

Maps $X$ run from label space to physical space. We use form pushforward,
or encode a physical vector field $u$ simply by storing $u\circ X$ on
labels. This latter encoding is the convention for both input and output
of `project`.

All spatial operators here (`project` etc.) take no time argument.
-/

section

/-- A criterion licensing use of the label map $X$ and its inverse. -/
structure Moves (X : ℝ → R3 → R3) : Prop where
  good : Good X
  outer : ∃ r : ℝ, ∀ t x, r < ‖x‖ → X t x = x
  pos : ∃ ε : ℝ, 0 < ε ∧ ∀ t x, ε ≤ (fderiv ℝ (X t) x).det

variable (X : R3 → R3)

/-- Pushforward as a two-form. -/
def carry (η : R3 → R3) := pullTwo (invFun X) η

/-- Pullback to labels of a carried one-form's components (no Jacobian
factor in this last pullback), i.e. multiply by inverse transpose. -/
def placed (p : R3 → R3) (x : R3) : R3 := transp (m := 3) (n := 3)
  (fderiv ℝ X x).inverse (p x)

/-- Velocity induced by carried vorticity, sampled on labels. -/
def vortex (η : R3 → R3) := biotSavart 0 (carry X η) ∘ X

/-- Leray projection (conjugated to label space). -/
def project (m : R3 → R3) := biotSavart 0 (curl (m ∘ invFun X)) ∘ X

end

/-!
## Wall cutoffs and support

The wall scale $D$ gives our work area in label space; geometry
available through radius $1.8D$. Rather than boundary conditions
for the approximate solves we use global fields with cutoffs.
For example approximate vorticity supported within $1.69D$.
-/

/-- Wall scale. -/
structure Wall where
  D : ℝ

namespace Wall

variable (w : Wall) {E : Type*}

def rim (l : ℝ) := 1.68 + 0.01 * l

/-- Support criterion at wall level $q$. -/
def Kept (q : ℝ) [Zero E] (f : ℝ → R3 → E) : Prop :=
  ∀ t x, q * w.D < ‖x‖ → f t x = 0

/-- Working support for vorticity and relatives. -/
abbrev In (l : ℝ) [Zero E] := w.Kept (E := E) (rim l)

/-- Working support for displacements, also kernel sources. -/
abbrev Here [Zero E] := w.Kept (E := E) 1.72

/-- Cutoff 1 through wall level $q$ and 0 from $r$. -/
def shutter (q r : ℝ) : ℝ → R3 → ℝ := fun _ => cutBall 0 (q * w.D) (r * w.D)

/-- Position-equation taper. -/
def taper := w.shutter 1.70 1.71

/-- Kernel output cutoff. -/
def lens := w.shutter 1.73 1.74

/-- Outer cutoff for geometry coefficients. -/
def shade := w.shutter 1.75 1.76

end Wall
end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
