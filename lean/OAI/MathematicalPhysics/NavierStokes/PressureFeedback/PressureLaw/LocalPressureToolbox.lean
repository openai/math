module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.HyperfiniteIndexSets

/-!
# Label fields: the local pressure toolbox

Operations on an open material-coordinate chart for Paper III §§N, pressure law.
After the language of fields, estimates and geometry, we give explicit
formulas for the label-local operations. Two key principles:

* Work with matrices modulo divergence gauge. Thus one can replace a matrix stress by its
  `reduce`, provided one also keeps track of the correction fields (`reduceK`, `reduceD`).
* In the reduced variables, the plane programs depend only on the **vacuum** frame, even on
  a geometry with vorticity. Hence one can characterize and fit plane programs by a single
  law across a region.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Thin jets with finitely many thick directions
-/

section

/-- Test chart, narrow directions with no derivative count, wide
directions with a derivative count. -/
structure Box (X : Type) where
  U : Set X
  test : Set X
  thin : X → Set X
  thick : Set X
  grade : ℕ

variable {ι X Y : Type}

namespace Box

/-- Keep all except the grade. -/
abbrev level (b : Box X) (k : ℕ) : Box X := { b with grade := k }

/-- Constant directions throughout. -/
abbrev all (U thin thick : Set X) (k : ℕ) : Box X :=
  ⟨U, univ, fun _ => thin, thick, k⟩

/-- Only narrow directions, i.e. CJet. -/
abbrev jet (U thin : Set X) : Box X := all U thin ∅ 0

end Box

variable [Index ι]
variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Regular, with uniform estimate on the test set. Typically used
on an open chart `b.U`. -/
structure Tab (b : Box X) (f : X → Y) (A : ℝ) : Prop where
  reg : RegularOn f b.U
  nonneg : 0 ≤ A
  pass : ∀ x ∈ b.U, x ∈ b.test → MixedJet (b.thin x) b.thick b.grade f x A

/-- A jointly regular family with uniform estimates. -/
structure Bill (b : Box X) (f : ι → X → Y) (A : ℝ) : Prop where
  store : Store b.U f
  tab : ∀ i, Tab b (f i) A

end

/-!
## Spacetime charts and estimates
-/

section

/-- Time and label. -/
abbrev Event := 𝓡 × AsymptoticVector3

abbrev FieldOn (Y : Type) := Event → Y

variable {Y : Type}

/-- Spatial slice at time t. -/
def slice (f : FieldOn Y) (t : 𝓡) (x : AsymptoticVector3) : Y := f (t, x)

/-- Support relative to a chart. (Uses explicit point argument for field manipulations.) -/
def Inside {X : Type} [Zero Y] (U K : Set X) (f : X → Y) : Prop :=
  ∀ x ∈ U, f x ≠ 0 → x ∈ K

/-- Spacetime domain. -/
structure Board where
  U : Set 𝓡
  Ω : Set AsymptoticVector3

namespace Board

abbrev slab (b : Board) (T : Set 𝓡) := T ×ˢ b.Ω
abbrev dom (b : Board) := b.slab b.U

/-- Support in K throughout. -/
def Holds [Zero Y] (b : Board) (K : Set AsymptoticVector3) (f : FieldOn Y) : Prop :=
  ∀ t ∈ b.U, Inside b.Ω K (slice f t)

/-- Suitable charts for regularity with temporal and spatial integration. -/
structure OK (b : Board) : Prop where
  openU : OpenRep b.U
  openΩ : OpenRep b.Ω
  interval : b.U.OrdConnected

theorem OK.open_dom {b : Board} (hb : b.OK) : OpenRep b.dom :=
  hb.openU.prod hb.openΩ

theorem OK.isOpen {b : Board} (hb : b.OK) : IsOpen b.dom := hb.open_dom.isOpen

end Board

/-- Thin directions include time directions, which may vary in time.
No spatial test-set restriction. The thin spatial directions may vary
spatially in estimates not involving spatial convolution. -/
structure Drum where
  span : Set 𝓡
  pace : 𝓡 → Set 𝓡
  thin : AsymptoticVector3 → Set AsymptoticVector3
  thick : Set AsymptoticVector3
  grade : ℕ

namespace Drum

/-- Lift spatial directions. -/
abbrev lift (P : Set AsymptoticVector3) : Set Event := {0} ×ˢ P

abbrev steps (d : Drum) (p : Event) := lift (d.thin p.2) ∪ (d.pace p.1 ×ˢ {0})

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Drum estimate at a point. -/
abbrev At (d : Drum) (f : FieldOn E) (p : Event) (A : ℝ) : Prop :=
  MixedJet (d.steps p) (lift d.thick) d.grade f p A

/-- Spacetime estimate domain. -/
def box (d : Drum) (b : Board) : Box Event where
  U := b.dom
  test := Prod.fst ⁻¹' d.span
  thin := d.steps
  thick := lift d.thick
  grade := d.grade

/-- At fixed time. -/
def spatial (d : Drum) (Ω : Set AsymptoticVector3) : Box AsymptoticVector3 :=
  ⟨Ω, univ, d.thin, d.thick, d.grade⟩

/-- Suitable for time integration with uniform estimates. -/
structure OK (d : Drum) (b : Board) : Prop where
  interval : d.span.OrdConnected
  subset : d.span ⊆ b.U
  size : ∀ t ∈ d.span, ‖t‖ ≤ 1
  slow : ∀ t ∈ d.span, ∀ w ∈ d.pace t, ‖w‖ ≤ 1

abbrev temp (T : Set 𝓡) (pace : 𝓡 → Set 𝓡)
    (thin thick : Set AsymptoticVector3) (k : ℕ) : Drum :=
  ⟨T, pace, fun _ => thin, thick, k⟩

/-- Time-independent directions, purely spatial. -/
abbrev space (T : Set 𝓡) (thin thick : Set AsymptoticVector3) (k : ℕ) : Drum :=
  temp T (fun _ => ∅) thin thick k

end Drum

end

/-!
## Geometry of the pressure law
-/

/-- Vacuum frame and normal data, grouped for regularity, estimates,
and comparisons. -/
abbrev Lamp := (AsymptoticMatrix3 × AsymptoticMatrix3) ×
    AsymptoticVector3 × AsymptoticVector3 × AsymptoticVector3

/-! Optional instance caches; open with `Matrix.Norms.Elementwise`. -/
namespace Quick

fast_space 𝓡 AsymptoticMatrix3
fast_instances AsymptoticMatrix3 [One, Mul, Inv, Ring]
fast_space 𝓡 Lamp

abbrev vecModel := (inferInstance : Model AsymptoticVector3 _)
abbrev eventModel := (inferInstance : Model Event _)
abbrev matModel := (inferInstance : Model AsymptoticMatrix3 _)
abbrev lampModel := (inferInstance : Model Lamp _)

attribute [scoped instance high] vecModel eventModel matModel lampModel

end Quick

open scoped Quick

namespace Lamp

/-- Vacuum deformation, determinant one. -/
def V (l : Lamp) : AsymptoticMatrix3 := l.1.1

/-- Vacuum strain. -/
def Av (l : Lamp) : AsymptoticMatrix3 := l.1.2

/-- Cross of the first two columns. -/
def N (l : Lamp) : AsymptoticVector3 := l.2.1

/-- N / |N|². -/
def C (l : Lamp) : AsymptoticVector3 := l.2.2.1

/-- Unit normal. -/
def n (l : Lamp) : AsymptoticVector3 := l.2.2.2

/-- Dual frame. -/
def G (l : Lamp) : AsymptoticMatrix3 := (l.V.adjugate)ᵀ

def normal (l : Lamp) : AsymptoticMatrix3 := Matrix.vecMulVec l.n l.n

def proj (l : Lamp) : AsymptoticMatrix3 := 1 - l.normal

structure OK (l : Lamp) : Prop where
  det : l.V.det = 1
  cross : l.N = crossProduct (l.V.col 0) (l.V.col 1)
  dual : l.C = (l.N ⬝ᵥ l.N)⁻¹ • l.N
  unit : l.n = (clen l.N)⁻¹ • l.N
  sym : l.Avᵀ = l.Av
  trace : l.Av.trace = 0

end Lamp

def Horizontal (x : AsymptoticVector3) : Prop := x 2 = 0

/-- Index of an interpolation station; there are five stations to realize
interpolation through degree four. -/
abbrev Station := Fin 5

/-- Fixed horizontal direction. -/
def fixed (i : Station) : AsymptoticVector3 := ![1, i.val, 0]

/-- Geometry at an event. -/
structure Spot where
  /-- Physical position. -/
  Y : AsymptoticVector3
  /-- Actual deformation. -/
  F : AsymptoticMatrix3
  /-- Actual velocity gradient. -/
  A : AsymptoticMatrix3
  L : Lamp

namespace Spot

/-- Vorticity matrix (sign convention: transpose minus original). -/
def B (s : Spot) : AsymptoticMatrix3 := s.Aᵀ - s.A

/-- Agreement of horizontal columns, and vacuum strain obtained by adding
the normal-column correction for vorticity. -/
structure OK (s : Spot) : Prop where
  lamp : s.L.OK
  det : 0 < s.F.det
  horiz : ∀ x : AsymptoticVector3, Horizontal x → s.L.V *ᵥ x = s.F *ᵥ x
  vacuum : s.L.Av = s.A + s.B * s.L.normal

end Spot

abbrev Lantern := Event → Lamp
abbrev Shot := AsymptoticVector3 → Spot
/-- Geometry across spacetime. -/
abbrev Vie := Event → Spot

namespace Shot

/-- Chart at one time. -/
def Y (s : Shot) (x : AsymptoticVector3) : AsymptoticVector3 := (s x).Y

def density (s : Shot) (x : AsymptoticVector3) : 𝓡 := (s x).F.det

structure OK (s : Shot) (Ω : Set AsymptoticVector3) : Prop where
  regY : RegularOn s.Y Ω
  regA : RegularOn (fun x => (s x).A) Ω
  regL : RegularOn (fun x => (s x).L) Ω
  spot : ∀ x ∈ Ω, (s x).OK
  inj : InjOn s.Y Ω
  jac : ∀ x ∈ Ω, jacobianWithin univ s.Y x = (s x).F

end Shot

/-- Time derivative in material coordinates. -/
def dot {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : FieldOn E) := dirDerivWithin univ (1, 0) f

namespace Vie

variable (g : Vie)

def shot (t : 𝓡) : Shot := slice g t

def Y (p : Event) : AsymptoticVector3 := (g p).Y
def F (p : Event) : AsymptoticMatrix3 := (g p).F
def A (p : Event) : AsymptoticMatrix3 := (g p).A
def L : Lantern := fun p => (g p).L
def B (p : Event) : AsymptoticMatrix3 := (g p).B
def V (p : Event) : AsymptoticMatrix3 := (g p).L.V
def Av (p : Event) : AsymptoticMatrix3 := (g p).L.Av

/-- Volume density, constant along trajectories. -/
def density (p : Event) : 𝓡 := (g.F p).det

/-- On an open chart: regular motion (preserves volume between times), vorticity transport,
and vacuum frame transported by vacuum strain. -/
structure OK (b : Board) : Prop where
  regY : RegularOn g.Y b.dom
  regF : RegularOn g.F b.dom
  regA : RegularOn g.A b.dom
  regL : RegularOn g.L b.dom
  spot : ∀ p ∈ b.dom, (g p).OK
  inj : ∀ t ∈ b.U, InjOn (g.shot t).Y b.Ω
  jac : ∀ p ∈ b.dom, jacobianWithin univ (g.shot p.1).Y p.2 = g.F p
  slope : ∀ p ∈ b.dom, dot g.F p = g.A p * g.F p
  frame : ∀ p ∈ b.dom, dot g.V p = g.Av p * g.V p
  cauchy : ∀ p ∈ b.dom, dot g.B p = -((g.A p)ᵀ * g.B p + g.B p * g.A p)

end Vie

/-!
## Column programs

Local in label, hence an operator on label-columns. Formulas organized to use **only**
algebra and time primitives, with no derivative count lost; designed to be interpreted by
the polynomial price calculus (see `Staff`).
-/

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

def interval (a b : 𝓡) (f : FieldOn E) (x : AsymptoticVector3) : E :=
  intervalIntegral a b fun t => f (t, x)

def integrate (a : 𝓡) (f : FieldOn E) : FieldOn E :=
  fun p => interval a p.1 f p.2
end

def wedge (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  Matrix.vecMulVec x y - Matrix.vecMulVec y x

/-- Frobenius pairing. -/
def contract (M N : AsymptoticMatrix3) : 𝓡 := (Mᵀ * N).trace

def skew (M : AsymptoticMatrix3) : AsymptoticMatrix3 := (2⁻¹ : 𝓡) • (M - Mᵀ)

def termR (A K : AsymptoticMatrix3) : AsymptoticMatrix3 := A * K - K * Aᵀ

def STF (M : AsymptoticMatrix3) : Prop := Mᵀ = M ∧ M.trace = 0

namespace Lamp

variable (l : Lamp)

/-- The instantaneous reduction. -/
def lead (S : AsymptoticMatrix3) : AsymptoticMatrix3 :=
  S - wedge (S *ᵥ l.N) l.C - (l.C ⬝ᵥ (S *ᵥ l.N)) • 1

/-- Material derivative of C. -/
def dC : AsymptoticVector3 :=
  (2 * contract l.Av l.normal) • l.C - l.Av *ᵥ l.C

/-- Lag part (evaluated on `carry`). -/
def lag (p : AsymptoticVector3) : AsymptoticMatrix3 :=
  let w := l.Av *ᵥ p
  wedge p l.dC - wedge w l.C + termR l.Av (wedge p l.C)
    + ((p ⬝ᵥ l.dC) - (w ⬝ᵥ l.C)) • 1

end Lamp

namespace Lantern

variable (L : Lantern) (a : 𝓡)

/-- Solve (D + Av) z = f with zero datum. -/
def passive (f : FieldOn AsymptoticVector3) (p : Event) : AsymptoticVector3 :=
  (L p).G *ᵥ integrate a (fun q => (L q).Vᵀ *ᵥ f q) p

/-- Solve (D - Av) z = f with zero datum. -/
def bay (f : FieldOn AsymptoticVector3) (p : Event) : AsymptoticVector3 :=
  (L p).V *ᵥ integrate a (fun q => (L q).Gᵀ *ᵥ f q) p

def carry (S : FieldOn AsymptoticMatrix3) : FieldOn AsymptoticVector3 :=
  L.passive a (fun p => -(S p *ᵥ (L p).N))

def redK (S : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticMatrix3 :=
  wedge (L.carry a S p) (L p).C

def redD (S : FieldOn AsymptoticMatrix3) (p : Event) : 𝓡 :=
  - (L.carry a S p ⬝ᵥ (L p).C)

/-- Vacuum reduction `S + D redK + termR Av redK - (D redD) • 1`.
Kills N on the right. -/
def red (S : FieldOn AsymptoticMatrix3) : FieldOn AsymptoticMatrix3 := fun p =>
  (L p).lead (S p) + (L p).lag (L.carry a S p)

def traceCost (M : FieldOn AsymptoticMatrix3) (p : Event) : 𝓡 :=
  -2 * ((L p).N ⬝ᵥ (L p).N) * integrate a
    (fun q => ((L q).C ⬝ᵥ (L q).C) * contract (L q).Av (M q)) p

/-- From trace-free M fit trace by adding a normal component.
This realizes `D trace = -2 * contract Av ...`. -/
def crown (M : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticMatrix3 :=
  M p + L.traceCost a M p • (L p).normal

/-- Reduced plane response (or plane superposition). -/
def bloom (M : FieldOn AsymptoticMatrix3) : FieldOn AsymptoticMatrix3 :=
  L.red a (L.crown a M)

end Lantern

/-- Symmetrization correction. -/
def symK (a : 𝓡) (S : FieldOn AsymptoticMatrix3) : FieldOn AsymptoticMatrix3 :=
  integrate a (fun p => -skew (S p))

namespace Vie

variable (g : Vie) (a : 𝓡) (S : FieldOn AsymptoticMatrix3)

/-- Symmetrize by a gauge change (adds `D symK + termR A symK`). -/
def symmetrize (p : Event) : AsymptoticMatrix3 :=
  S p - skew (S p) + termR (g.A p) (symK a S p)

/-- Difference of gauge terms actual vs vacuum. -/
def rebate (p : Event) : AsymptoticMatrix3 :=
  termR (g.A p - g.Av p) (g.L.redK a S p)

/-- Actual reduction after symmetrization.
Like vacuum reduction, but with A instead of Av in the gauge change. -/
def reduce : FieldOn AsymptoticMatrix3 := fun p =>
  let T := g.symmetrize a S
  g.L.red a T p + g.rebate a T p

/-- Full corrections. -/
def reduceK (p : Event) : AsymptoticMatrix3 :=
  symK a S p + g.L.redK a (g.symmetrize a S) p

def reduceD : FieldOn 𝓡 :=
  g.L.redD a (g.symmetrize a S)

/-- Compensate for actual vs vacuum: its vacuum reduction equals `reduce`. -/
def compensate (p : Event) : AsymptoticMatrix3 :=
  let T := g.symmetrize a S
  T p + g.rebate a T p

/-- Now add an isotropic term so that `D trace = -2 * contract Av ...`. -/
def furnish (p : Event) : AsymptoticMatrix3 :=
  let T := g.compensate a S
  T p - (((T p).trace + 2 * integrate a (fun q => contract (g.Av q) (T q)) p) / 3) • 1

/-- Craft trace-free input for `bloom`, to realize `reduce`. -/
def craft (p : Event) : AsymptoticMatrix3 :=
  let M := g.furnish a S p
  M - M.trace • (g.L p).normal

end Vie

/-!
## Plane programs
-/

abbrev Duo := 𝓡 × 𝓡

namespace Lamp

/-- Rotated physical direction. u is horizontal in labels. -/
def w (l : Lamp) (u : AsymptoticVector3) : AsymptoticVector3 :=
  crossProduct l.n (l.V *ᵥ u)

def modeD (l : Lamp) (u : AsymptoticVector3) : AsymptoticMatrix3 :=
  let v := l.w u
  Matrix.vecMulVec v v - (v ⬝ᵥ v) • l.normal

def modeM (l : Lamp) (u : AsymptoticVector3) : AsymptoticMatrix3 :=
  Matrix.vecMulVec (l.w u) l.n + Matrix.vecMulVec l.n (l.w u)

/-- Birth tensor: trace-free plane mode, polynomial in direction. -/
def birth (l : Lamp) (u : AsymptoticVector3) (c : Duo) : AsymptoticMatrix3 :=
  c.1 • l.modeD u + c.2 • l.modeM u

/-- Instantaneous command: the birth followed by instantaneous reduction.
In the command, the crown adjustment and the carry have a time primitive.
Thus they drop out at the anchor (and are lower order in rapid-time testing). -/
def attack (l : Lamp) (u : AsymptoticVector3) (c : Duo) : AsymptoticMatrix3 :=
  l.lead (l.birth u c)

end Lamp

/-- Project orthogonally to the complement of d. -/
def screen (d : AsymptoticVector3) : AsymptoticMatrix3 :=
  1 - (d ⬝ᵥ d)⁻¹ • Matrix.vecMulVec d d

/-- Trace-free part via the screen (d nonzero). -/
def planeTF (d : AsymptoticVector3) (S : AsymptoticMatrix3) : AsymptoticMatrix3 :=
  S - (S.trace / 2) • screen d

/-- In the plane formulation, fit trace along the full screen.
Used also at the interface to Roll. -/
def planeExtend (A : FieldOn AsymptoticMatrix3) (d : FieldOn AsymptoticVector3)
    (a : 𝓡) (M : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticMatrix3 :=
  let charge := integrate a (fun q => contract (A q) (M q) / clen (d q)) p
  M p - (clen (d p) * charge) • screen (d p)

namespace Lantern

variable (L : Lantern)

def direction (u : AsymptoticVector3 → AsymptoticVector3) (p : Event) : AsymptoticVector3 :=
  (L p).V *ᵥ u p.2

def birth (u : AsymptoticVector3 → AsymptoticVector3)
    (c : FieldOn Duo) (p : Event) : AsymptoticMatrix3 :=
  (L p).birth (u p.2) (c p)

def tf (u : AsymptoticVector3 → AsymptoticVector3)
    (S : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticMatrix3 :=
  planeTF (L.direction u p) (S p)

variable (a : 𝓡) (u : AsymptoticVector3 → AsymptoticVector3)

/-- Fit trace instead from prescribed in-plane trace-free part. -/
def extend (M : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticMatrix3 :=
  planeExtend (fun q => (L q).Av) (L.direction u) a M p

/-- Action from Duo program. -/
def cmd (c : FieldOn Duo) : FieldOn AsymptoticMatrix3 :=
  L.bloom a (L.birth u c)

/-- Action from TF program. -/
def cmdTF (M : FieldOn AsymptoticMatrix3) : FieldOn AsymptoticMatrix3 :=
  L.red a (L.extend a u M)

/-- Convert Duo to TF program. Multiply this by a temporal cutoff
for the tapered version. -/
def script (c : FieldOn Duo) : FieldOn AsymptoticMatrix3 :=
  L.tf u (L.crown a (L.birth u c))

end Lantern

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
