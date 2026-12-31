module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory

/-!
# Solving the axial-era oscillators

Part of ADS D, in particular the axial reduction with its loads; see also
F D2–3.

The last oscillator elimination, at which we want to run aperture controls
and make axial corrections, lives here. We have:

* an oracle describing **prior** effective equations and their pricing and
  grammatical rules (including toggling of loads);
* one clock axis, packaging many kinds of oscillations;
* an actual (not formal series) vacuum solve over that oracle;
* the follow-on optical elimination to arbitrarily high, but finite, precision.

This file is about the mechanism, not assembly of the axis or its
calibration in any of the geometric settings.

A key feature: **inflation**. If we present inputs to the solve depending
on auxiliary variables, we can give a new grammar by tensoring the original
one against a suitable space of functions of those variables. For example,
we can use analytic auxiliary variables to get estimates for variations
of solutions, or to differentiate through the solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Raw
open scoped Classical

variable [Zoom]

/-- The sky: passive coordinates (two rotations and one extra). -/
abbrev Air := Fin 3 → K

/-- Runs of the oracle/solve; successively introducing more loads. -/
inductive Load where
  | bare
  | first
  | second
  | full
deriving DecidableEq

def Load.prev : Load → Load
  | .bare | .first => .bare
  | .second => .first
  | .full => .second

/-! ## Grammars and inflation -/

/-- Space of scalar fields on `X`, as a predicate. -/
abbrev Space (X : Type) := (X → KC) → Prop

namespace Space

variable {X Y R S : Type}

def Matrix (P : Space X) (m : X → KM) : Prop :=
  ∀ i j, P (fun x => m x i j)

def atom (P : Space X) (Q : Space Y) : Space (X × Y) :=
  fun f => ∃ g h, P g ∧ Q h ∧ f = fun x => g x.1 * h x.2

/-- Presentation for the hull API. -/
def unit (P : Space X) : (Unit → X → KC) → Prop :=
  fun f => P (f ())

variable [Prices X] [Reps X R]

def Stable (P : Space X) : Prop := Hull.Stable P.unit

def closure (P : Space X) : Space X :=
  fun f => Hull P.unit (fun _ => f)

/-- Inflating: tensor a space on the left. -/
def tensor [Prices Y] [Reps Y S] (P : Space X) (Q : Space Y) : Space (X × Y) :=
  (P.atom Q).closure

/-- Like a DSL algebra, ungraded and with some regularity. -/
structure Full [Sub X] [Arcs X] (P : Space X) (w : ℝ) : Prop where
  stable : P.Stable
  one : P 1
  mul {f g} : P f → P g → P (f * g)
  width {f} : P f → UniformZ w f

end Space

/-- Auxiliary variables. -/
abbrev Aux (ρ : Type) := ρ → K

/-- Waves on one axis, with sky. -/
abbrev Site (i : Type) := Air × Clock i × K4

/-- Also momentum. -/
abbrev View (i : Type) := Air × Clock i × K4 × K4

/-- Angular factor criterion; no clock or auxiliary variables. -/
abbrev Ether := (Air → OH) → Prop

variable {i ρ : Type}

section Optics
variable {X Y R : Type}
variable (viewX : Y → X) (viewA : Y → Air × (K4 × K4))

def color (A : Ether) (P : Space X) : Space Y :=
  fun f => ∃ c g, A c ∧ P g ∧ f = fun y => c (viewA y).1 (viewA y).2 * g (viewX y)

/-- Tensor with an ether and then close on Ω, as in `Lucid.tint`. -/
def tint [Prices Y] [Reps Y R] (Ω : Avg.Port) (A : Ether) (P : Space X) :
    Space Y :=
  fun f => Lucid.Shade (fun _ => {y | (viewA y).2 ∈ Ω})
    (Hull (color viewX viewA A P).unit) (fun _ => f)

def View.site (v : View i) : Site i := (v.1, v.2.1, v.2.2.1)

def View.angle (v : View i) : Air × (K4 × K4) := (v.1, v.2.2)

def skySite (z : Aux ρ × View i) : Aux ρ × Site i := (z.1, z.2.site)

def skyAngle (z : Aux ρ × View i) : Air × (K4 × K4) := z.2.angle

abbrev Tint (Ω : Avg.Port) (A : Ether) (P : Space (Site i)) : Space (View i) :=
  tint View.site View.angle Ω A P

abbrev TintAux (Ω : Avg.Port) (A : Ether) (P : Space (Aux ρ × Site i)) :
    Space (Aux ρ × View i) :=
  tint skySite skyAngle Ω A P

end Optics

/-! ## Oracle -/

/-- Prior effective equations, their prices and generators. -/
structure Oracle where
  Λ : KC
  venue : Air → MF
  serve : Load → Air → MF → MF
  light : Load → Air → MF → OH
  Ω : Avg.Port
  cue : Load → Track Air
  ether : Load → Ether
  /-- Global width and also our working cost -/
  w : ℝ
  /-- Metric price threshold for loaded calls -/
  base : ℝ
  /-- Toggle cost -/
  cost : Load → ℝ

namespace Oracle

variable (r : Oracle)

def floor : Load → ℝ
  | .bare => 10^6 * r.w
  | _ => r.base

structure Ready (l : Load) (a : Air) (g : MF) : Prop where
  symm (x) : (g x).IsSymm
  width : UniformZ r.w g
  price : Price (r.floor l) (g - r.venue a)

variable {r}

def signal (c : Air → K4 → KC) (z : Aux ρ × Site i) : KC :=
  c z.2.1 z.2.2.2

def echo (E : Air → (K4 → KC) → K4 → KC)
    (f : Aux ρ × Site i → KC) : Aux ρ × Site i → KC :=
  fun (t, a, θ, x) => E a (fun y => f (t, a, θ, y)) x

/-- Soundness as in `Track.Sound`, on our variables, with an added width
requirement. -/
structure Aura (r : Oracle) (l : Load) (P : Space (Aux ρ × Site i)) :
    Prop extends P.Full r.w where
  signal {c} : c ∈ (r.cue l).cue → P (Oracle.signal c)
  echo {E f} : E ∈ (r.cue l).move → P f → P (Oracle.echo E f)
  translate : ∃ v, ∀ ⦃f⦄, P f → ∀ h : K4, Price v h →
    P (fun (t, a, θ, x) => f (t, a, θ, x + h))

def FrameReady (r : Oracle) (l : Load) (m : Aux ρ × Site i → KM) : Prop :=
  ∀ t a θ, r.Ready l a (fun x => m (t, a, θ, x))

def densities (r : Oracle) (l : Load) (m : Aux ρ × Site i → KM) :
    Aux ρ × Site i → KM :=
  fun (t, a, θ, x) => r.serve l a (fun y => m (t, a, θ, y)) x

def rays (r : Oracle) (l : Load) (m : Aux ρ × Site i → KM) :
    Aux ρ × View i → KC :=
  fun (t, a, θ, z) => r.light l a (fun y => m (t, a, θ, y)) z

structure Valid (r : Oracle) : Prop where
  pos : 0 < r.w
  large : 10^6 * r.w ≤ r.base
  high (l) : 2 * r.base ≤ r.cost l
  wide : Avg.Wide r.w r.Ω
  lambda : Price (-r.w) r.Λ
  patch (a x) : Raw.Patch r.w (r.venue a) x
  bare (a g) : r.serve .bare a g = Raw.E r.Λ g
  ray (a g) : r.light .bare a g = Score.Q g
  price_Q {a g} : r.Ready .bare a g → PriceOn r.Ω (-r.w) (Score.Q g)
  lip_Q {a g g' p} : r.Ready .bare a g → r.Ready .bare a g' → Price p (g - g') →
    PriceOn r.Ω (p - 100 * r.w) (Score.Q g - Score.Q g')
  symm {l a g} : r.Ready l a g → ∀ x, (r.serve l a g x).IsSymm
  toggle {l a g} : r.Ready l a g →
    Price (r.cost l) (r.serve l a g - r.serve l.prev a g) ∧
    PriceOn r.Ω (r.cost l) (r.light l a g - r.light l.prev a g)
  normal {i ρ : Type} [Finite i] [Finite ρ] {l E} :
    E ∈ (r.cue l).move →
    Hull.IsNormal (fun (f : Unit → Aux ρ × Site i → KC) (u : Unit) => Oracle.echo E (f u))
  /-- Preservation, with passive parameters. -/
  preserve {i ρ : Type} [Finite i] [Finite ρ] {l}
      {P : Space (Aux ρ × Site i)} {m : Aux ρ × Site i → KM} :
    r.Aura l P → r.FrameReady l m → P.Matrix m →
      P.Matrix (r.densities l m) ∧ TintAux r.Ω (r.ether l) P (r.rays l m)

end Oracle

/-! ## Solve -/

/-- Input: base metric and seed, in family over the sky. -/
abbrev Fuel (i : Type) := (Air → MF) × (Air → MP i)

/-- Output of the solve. `y` is the metric oscillation;
`F,H` are the oracle density and Hamiltonian after adding that
oscillation. The new effective density is the mean of `F`;
`J` is the new effective Hamiltonian with passage witness `pass`. -/
structure Output (i : Type) where
  y : Air → MP i
  F : Air → MP i
  H : Air → OP i
  J : Air → OH
  pass : Air → Avg.Passage i

namespace Output

def G (o : Output i) (ℓ : ℕ) : Air → OP i := fun a => (o.pass a).G ℓ
def V (o : Output i) (ℓ : ℕ) : Air → OH := fun a => (o.pass a).V ℓ
def eff [Finite i] (o : Output i) : Air → MF := fun a => Clock.mean (o.F a)

end Output

/-- The solve data. In use, the operators may already include a retention
choice (e.g. a projection off TT). Then one can use part of the seed
to prescribe retained data. -/
structure Furnace (i : Type) where
  oracle : Oracle
  ops : Air → Ops (Clock i)
  dev : Air → Avg.Device i
  cap : ℕ

namespace Furnace

variable (f : Furnace i)

def serve (l : Load) (g : Air → MF) (y : Air → MP i) : Air → MP i :=
  fun a (θ, x) => f.oracle.serve l a (g a + freeze (y a) θ) x

def light (l : Load) (g : Air → MF) (y : Air → MP i) : Air → OP i :=
  fun a (θ, z) => f.oracle.light l a (g a + freeze (y a) θ) z

variable [Finite i]

/-- Right hand side for the fixed point equation in `y`. -/
def step (l : Load) (k : Fuel i) (y : Air → MP i) : Air → MP i :=
  fun a => k.2 a + (f.ops a).C (y a) - (f.ops a).T (Clock.osc (f.serve l k.1 y a))

@[no_expose] def stage (l : Load) (k : Fuel i) (n : ℕ) : Air → MP i :=
  (f.step l k)^[n] 0

@[simp] theorem stage_zero (l : Load) (k : Fuel i) : f.stage l k 0 = 0 := by
  rw [stage]; exact Function.iterate_zero_apply _ _

theorem stage_next (l : Load) (k : Fuel i) (n : ℕ) :
    f.stage l k (n + 1) = f.step l k (f.stage l k n) :=
  Function.iterate_succ_apply' ..

/-- For optics, use a single formal tag to count the small perturbation. -/
def start (q : OH) (H : OP i) : Series Unit (OP i) :=
  ⟨fun d => if d = 0 then inert q else if d.size = 1 then H - inert q else 0⟩

def finish (l : Load) (g : Air → MF) (y : Air → MP i) : Output i :=
  let H := f.light l g y
  let S := fun a => start (Score.Q (g a)) (H a)
  ⟨y, f.serve l g y, H,
   (fun a => ((f.dev a).turn (S a)).eval f.cap),
   fun a => (f.dev a).passage f.cap (S a)⟩

/-- The actual solve. -/
@[no_expose] def solve (l : Load) (k : Fuel i) : Output i :=
  f.finish l k.1 (Classical.epsilon (Convs (f.stage l k)))

theorem solve_finish (l : Load) (k : Fuel i) :
    f.solve l k = f.finish l k.1 (f.solve l k).y := by
  rfl

theorem solve_F (l : Load) (k : Fuel i) :
    (f.solve l k).F = f.serve l k.1 (f.solve l k).y := by
  rfl

theorem solve_H (l : Load) (k : Fuel i) :
    (f.solve l k).H = f.light l k.1 (f.solve l k).y := by
  rfl

theorem solve_y (l : Load) (k : Fuel i) :
    (f.solve l k).y = Classical.epsilon (Convs (f.stage l k)) := by
  rfl

end Furnace

/-! ## The hearth: certification data

Qualitative admissibility uses an ungraded scalar space. In particular:

* It should be an aura after inflation. Thus we can appeal to the oracle.
* The vacuum operators should be available on it; also after inflation.
* Its oscillatory part gives admissibility for contraction and recovery on
  the axis (or a part thereof), provided also the metric oscillations lie
  in slices.
* With angular factors we ask for the single-axis optical averaging
  hypotheses, again after inflation.
-/

/-- Certification choices for a solve. -/
structure Hearth (i : Type) where
  space : Space (Site i)
  ether : Ether
  plan : Air → Axis.Plan i
  wt : Air → ℝ → MP i → Prop
  guard : Air → Avg.Guard i
  gain : ℝ

namespace Hearth

variable (h : Hearth i) (f : Furnace i)

def Has (y : Air → MP i) : Prop := h.space.Matrix (fun z => y z.1 z.2)
def Met (g : Air → MF) : Prop := h.Has (fun a => inert (g a))

def Nice (H : Air → OP i) : Prop :=
  Tint f.oracle.Ω h.ether h.space (fun z => H z.1 z.2)

variable (R : Space (Aux ρ))

def HasAux (y : Aux ρ → Air → MP i) : Prop :=
  (R.tensor h.space).Matrix (fun z => y z.1 z.2.1 z.2.2)

def MetAux (g : Aux ρ → Air → MF) : Prop :=
  h.HasAux R (fun t a => inert (g t a))

def NiceAux (H : Aux ρ → Air → OP i) : Prop :=
  TintAux f.oracle.Ω h.ether (R.tensor h.space) (fun z => H z.1 z.2.1 z.2.2)

def frame : Avg.Frame (Aux ρ × Air) Unit (Clock i) where
  Ω _ := f.oracle.Ω
  G _ J := h.NiceAux f R (fun t a => J (t, a))
  degrees := Set.univ
  w := f.oracle.w
  ε := h.gain

variable [Finite i]

/-- Metric admissibility. -/
def Accepts (l : Load) (g : Air → MF) : Prop :=
  h.Met g ∧ ∀ a, f.oracle.Ready l a (g a)

/-- Wave (or seed) admissibility. -/
structure Wave (y : Air → MP i) : Prop where
  has : h.Has y
  mean (a) : Clock.mean (y a) = 0
  sliced (a) : (h.plan a).Sliced (y a)

structure Paid (l : Load) (k : Fuel i) : Prop where
  metric : h.Accepts f l k.1
  wave : h.Wave k.2
  price : Price (f.oracle.floor l + f.oracle.w) k.2

/-- Inflation obligations, per full auxiliary space. -/
structure Amp (l : Load) : Prop where
  aura : f.oracle.Aura l (R.tensor h.space)
  aura_bare : f.oracle.Aura .bare (R.tensor h.space)
  mean {y} : h.HasAux R y → h.MetAux R (fun t a => Clock.mean (y t a))
  C {y} : h.HasAux R y → h.HasAux R (fun t a => (f.ops a).C (Clock.osc (y t a)))
  T {y} : h.HasAux R y → h.HasAux R (fun t a => (f.ops a).T (Clock.osc (y t a)))
  single (g : Aux ρ → Air → MF) : (∀ t, h.Accepts f .bare (g t)) →
    (h.frame f R).Single
      (fun p => f.dev p.2) (fun p => h.guard p.2) (fun p => Score.Q (g p.1 p.2))

/-- Certification hypotheses at a load (and the bare load). -/
structure Lit (l : Load) : Prop where
  valid : f.oracle.Valid
  cap : 1 ≤ f.cap
  gain : 0 < h.gain
  le : h.gain ≤ f.oracle.w
  full : h.space.Full f.oracle.w
  angle {c} : h.ether c → Lifts (Function.uncurry c)
  ether : f.oracle.ether l ≤ h.ether
  ether_bare : f.oracle.ether .bare ≤ h.ether
  amp {ρ : Type} [Finite ρ] {P : Space (Aux ρ)} :
    P.Full f.oracle.w → h.Amp f P l

  /-- Frequency zero excluded from the plan. -/
  dc (a) : (0 : Clock i) ∉ (h.plan a).range
  fine {y} : h.Has y → ∀ a, (h.plan a).FineM (Clock.osc (y a))
  symm (a) {y} : (h.plan a).Basic y → (h.plan a).Sliced y → ∀ z, (y z).IsSymm
  background {g} : h.Accepts f .bare g → ∀ a, (h.plan a).Background (g a)

  C (a) {y} : (h.plan a).Basic y →
    (h.plan a).Basic ((f.ops a).C y) ∧ (h.plan a).Sliced ((f.ops a).C y)
  T (a) {y} : (h.plan a).Basic y →
    (h.plan a).Basic ((f.ops a).T y) ∧ (h.plan a).Sliced ((f.ops a).T y)
  linearC (a) : IsLinearMap KC (f.ops a).C
  linearT (a) : IsLinearMap KC (f.ops a).T
  contracts (a) :
    (f.ops a).Contracts (h.plan a).zone f.oracle.Λ f.oracle.w h.gain (h.wt a)

/-- Closed linear feedback relation. -/
structure Feedback (s y F : Air → MP i) : Prop where
  seed : h.Wave s
  wave : h.Wave y
  has : h.Has F
  fixed (a) : y a = s a + (f.ops a).C (y a) - (f.ops a).T (Clock.osc (F a))

/-- Optical passage claim including prices sensitive to time degree. -/
structure Passes (c r : ℝ) (o : Output i) : Prop where
  claim (a) : (o.pass a).Claim f.oracle.Ω f.oracle.w r (c * (f.cap + 1))
    (f.dev a) (h.guard a) (o.H a) (o.J a)
  lateG (a) (ℓ : ℕ) : Above f.oracle.Ω (c * (ℓ + 1)) (o.G ℓ a)
  lateV (a) (ℓ : ℕ) : PriceOn f.oracle.Ω (c * (ℓ + 1)) (o.V ℓ a)

/-- Output regularity. -/
structure Graded (o : Output i) : Prop where
  y : h.Wave o.y
  F : h.Has o.F
  eff : h.Met o.eff
  H : h.Nice f o.H
  J : h.Nice f (fun a => inert (o.J a))
  G (ℓ) : h.Nice f (o.G ℓ)
  V (ℓ) : h.Nice f (fun a => inert (o.V ℓ a))

/-- Output regularity, inflated. -/
structure Amplified (o : Aux ρ → Output i) : Prop where
  y : h.HasAux R (fun t => (o t).y)
  F : h.HasAux R (fun t => (o t).F)
  eff : h.MetAux R (fun t => (o t).eff)
  H : h.NiceAux f R (fun t => (o t).H)
  J : h.NiceAux f R (fun t a => inert ((o t).J a))
  G (ℓ) : h.NiceAux f R (fun t => (o t).G ℓ)
  V (ℓ) : h.NiceAux f R (fun t a => inert ((o t).V ℓ a))

/-- Properties at a paid input. -/
structure Ticket (l : Load) (k : Fuel i) (o : Output i) : Prop where
  graded : h.Graded f o
  feedback : h.Feedback f k.2 o.y o.F
  ready (a θ) : f.oracle.Ready l a (k.1 a + freeze (o.y a) θ)
  y_price (p) : Price (p + f.oracle.w) k.2 → Price p o.y
  /-- When the toggle corrections and seed are sufficiently expensive,
  we get good passage precision and reserve. Exposes sharper control as
  well (through `pass`). -/
  heat {p} : Price (p + f.oracle.w) k.2 →
    (l = .bare ∨ p ≤ min (f.oracle.cost l)
      (min (f.oracle.cost l.prev) (f.oracle.cost l.prev.prev))) →
    Price (p - 10000 * f.oracle.w) (o.F - fun a => inert (Raw.E f.oracle.Λ (k.1 a))) ∧
    (∀ a, Above f.oracle.Ω (p - 100 * f.oracle.w) (o.H a - inert (Score.Q (k.1 a))))
  pass {c r} : 0 ≤ c → 100 * f.oracle.w ≤ r →
    (∀ a, Above f.oracle.Ω (c + r + 1000 * f.oracle.w) (o.H a - inert (Score.Q (k.1 a)))) →
    h.Passes f c r o

end Hearth

namespace Output

/-- Baseline output used for estimates. -/
def base (Λ : KC) (g : Air → MF) : Output i where
  y := 0
  F := fun a => inert (Raw.E Λ (g a))
  H := fun a => inert (Score.Q (g a))
  J := fun a => Score.Q (g a)
  pass := fun _ => { cap := 0, G := 0, V := 0 }

/-- Closeness in price. Optical only measured on the cone domain;
passage witnesses compared at every coefficient. -/
structure Close [Finite i] (o : Output i) (Ω : Avg.Port) (p : ℝ) (o' : Output i) : Prop where
  y : Price p (o.y - o'.y)
  F : Price p (o.F - o'.F)
  eff : Price p (o.eff - o'.eff)
  H (a) : Above Ω p (o.H a - o'.H a)
  J (a) : PriceOn Ω p (o.J a - o'.J a)
  G (ℓ a) : Above Ω p (o.G ℓ a - o'.G ℓ a)
  V (ℓ a) : PriceOn Ω p (o.V ℓ a - o'.V ℓ a)

/-- Correction to effective density. -/
def rebate [Finite i] (o : Output i) (Λ : KC) (g : Air → MF) : Air → MF :=
  fun a => o.eff a - Raw.E Λ (g a)

end Output

/-! ## API -/

local macro "∀hearth " i:ident ppSpace h:ident ppSpace f:ident ppSpace l:ident ", " e:term :
    term =>
  `(∀ [Zoom] {$i : Type} [Finite $i] {$h : Hearth $i} {$f : Furnace $i} {$l : Load}, $e)

local macro "∀lit " i:ident ppSpace h:ident ppSpace f:ident ppSpace l:ident ", " e:term : term =>
  `(∀hearth $i $h $f $l, Hearth.Lit $h $f $l → $e)

local macro "∀paid " i:ident ppSpace h:ident ppSpace f:ident ppSpace l:ident ppSpace k:ident
    ", " e:term : term =>
  `(∀lit $i $h $f $l, ∀ {$k}, Hearth.Paid $h $f $l $k → $e)

/-- Core estimates and certification for a furnace. -/
class BoilerTheory : Prop where
  ticket : ∀paid i h f l k, h.Ticket f l k (f.solve l k)

  inflate : ∀lit i h f l, ∀ {ρ : Type} [Finite ρ] {R : Space (Aux ρ)} {k : Aux ρ → Fuel i},
    R.Full f.oracle.w → (∀ t, h.Paid f l (k t)) →
    h.MetAux R (fun t => (k t).1) → h.HasAux R (fun t => (k t).2) →
    h.Amplified f R (fun t => f.solve l (k t))

  converges : ∀paid i h f l k, Convs (f.stage l k) (f.solve l k).y

  stage_wave : ∀paid i h f l k, ∀ n, h.Wave (f.stage l k n)
  stage_price : ∀paid i h f l k, ∀ n, Price (f.oracle.floor l) (f.stage l k n)

  /-- Stability with respect to an error in the fixed point equation. -/
  robust : ∀paid i h f l k, ∀ {y p},
    h.Wave y → Price (f.oracle.floor l) y →
    Price p (y - f.step l k y) → Price (p - f.oracle.w) (y - (f.solve l k).y)

  anchor : ∀paid i h f l k,
    (f.solve l k).Close f.oracle.Ω (f.oracle.floor l - 20000 * f.oracle.w)
      (Output.base f.oracle.Λ k.1)

  stability : ∀paid i h f l k, ∀ {k' p},
    h.Paid f l k' → Price p (k - k') →
    (f.solve l k).Close f.oracle.Ω (p - 10^5 * f.oracle.w) (f.solve l k')

  rebate : ∀paid i h f l k, ∀ {k' p},
    h.Paid f l k' → Price p (k - k') →
    Price (p + f.oracle.floor l - 10^5 * f.oracle.w)
      ((f.solve l k).rebate f.oracle.Λ k.1 - (f.solve l k').rebate f.oracle.Λ k'.1)

  toggle : ∀lit i h f l, h.Lit f l.prev → ∀ {k}, h.Paid f l k →
    ∀ {e}, e ≤ f.oracle.floor l.prev * (f.cap + 1) / 2 → e ≤ f.oracle.cost l →
    (f.solve l k).Close f.oracle.Ω (e - 10^5 * f.oracle.w) (f.solve l.prev k)

  -- Feedback is closed linear.
  zero_feedback : ∀lit i h f l, h.Feedback f 0 0 0
  add_feedback : ∀lit i h f l, ∀ {s y F s' y' F'},
    h.Feedback f s y F → h.Feedback f s' y' F' →
    h.Feedback f (s + s') (y + y') (F + F')
  smul_feedback : ∀lit i h f l, ∀ {s y F},
    h.Feedback f s y F → ∀ c : KC, h.Feedback f (c • s) (c • y) (c • F)
  limit_feedback : ∀lit i h f l, ∀ {g}, h.Accepts f l g →
    ∀ {s y F : Air → MP i} {sn yn Fn : ℕ → Air → MP i},
      (∀ n, h.Feedback f (sn n) (yn n) (Fn n)) →
      Convs sn s → Convs yn y → Convs Fn F → h.Feedback f s y F

namespace Hearth.Lit
export BoilerTheory (ticket inflate converges stage_wave stage_price robust anchor stability
  rebate toggle zero_feedback add_feedback smul_feedback limit_feedback)
end Hearth.Lit

/-! ## Certification helpers -/

namespace Oracle.Valid
variable {r : Oracle} {a : Air} {g : MF} {l : Load}

theorem floor_le (h : r.Valid) (l : Load) : r.floor l ≤ r.base := by
  cases l
  · exact h.large
  all_goals exact le_rfl

theorem floor_bare (h : r.Valid) (l : Load) : r.floor .bare ≤ r.floor l := by
  cases l
  · exact le_rfl
  all_goals exact h.large

theorem floor_prev (h : r.Valid) (l : Load) : r.floor l.prev ≤ r.floor l := by
  cases l <;> first | exact le_rfl | exact h.large

theorem floor_double (h : r.Valid) (l : Load) : 2 * r.floor l ≤ r.cost l :=
  (mul_le_mul_of_nonneg_left (h.floor_le _) (by norm_num)).trans (h.high _)

theorem floor_large (h : r.Valid) (l : Load) : 10^6 * r.w ≤ r.floor l :=
  h.floor_bare _

theorem floor_pos (h : r.Valid) (l : Load) : 0 < r.floor l :=
  (mul_pos (by norm_num) h.pos).trans_le (h.floor_large l)

theorem bare_ready (h : r.Valid) (hg : r.Ready l a g) : r.Ready .bare a g :=
  ⟨hg.symm, hg.width, hg.price.mono (h.floor_bare _)⟩

theorem prev_ready (h : r.Valid) (hg : r.Ready l a g) : r.Ready l.prev a g :=
  ⟨hg.symm, hg.width, hg.price.mono (h.floor_prev _)⟩

end Oracle.Valid

namespace Output.Close
variable [Finite i] {o x y : Output i} {Ω : Avg.Port} {p q : ℝ}

theorem mono (h : x.Close Ω p y) (hp : q ≤ p) : x.Close Ω q y where
  y := h.y.mono hp
  F := h.F.mono hp
  eff := h.eff.mono hp
  H a := (h.H a).mono hp
  J a := (h.J a).mono hp
  G ℓ a := (h.G ℓ a).mono hp
  V ℓ a := (h.V ℓ a).mono hp

theorem subset {Ω' : Avg.Port} (h : x.Close Ω p y) (hs : Ω' ⊆ Ω) : x.Close Ω' p y :=
  ⟨h.y, h.F, h.eff,
    fun a => (h.H a).subset fun _ hz => hs hz, fun a => (h.J a).subset hs,
    fun ℓ a => (h.G ℓ a).subset fun _ hz => hs hz, fun ℓ a => (h.V ℓ a).subset hs⟩

theorem refl : x.Close Ω p x := by
  constructor <;> intros <;> rw [sub_self]
  all_goals exact .zero

theorem symm (h : x.Close Ω p y) : y.Close Ω p x where
  y := h.y.sub_symm
  F := h.F.sub_symm
  eff := h.eff.sub_symm
  H a := (h.H a).sub_symm
  J a := (h.J a).sub_symm
  G ℓ a := (h.G ℓ a).sub_symm
  V ℓ a := (h.V ℓ a).sub_symm

theorem trans (h : o.Close Ω p x) (hx : x.Close Ω p y) : o.Close Ω p y where
  y := h.y.sub_trans hx.y
  F := h.F.sub_trans hx.F
  eff := h.eff.sub_trans hx.eff
  H a := (h.H a).sub_trans (hx.H a)
  J a := (h.J a).sub_trans (hx.J a)
  G ℓ a := (h.G ℓ a).sub_trans (hx.G ℓ a)
  V ℓ a := (h.V ℓ a).sub_trans (hx.V ℓ a)

end Output.Close

namespace Hearth.Lit

variable [Finite i] {h : Hearth i} {f : Furnace i} {k : Fuel i} {l : Load} (hl : h.Lit f l)
include hl

theorem bare : h.Lit f .bare :=
  { hl with
    ether := hl.ether_bare
    amp := by
      intro ρ _ _ hR
      exact { hl.amp hR with aura := (hl.amp hR).aura_bare } }

theorem paid_bare (hp : h.Paid f l k) : h.Paid f .bare k :=
  ⟨⟨hp.metric.1, fun a => hl.valid.bare_ready (hp.metric.2 a)⟩, hp.wave,
    hp.price.mono (by gcongr; exact hl.valid.floor_bare l)⟩

theorem paid_prev (hp : h.Paid f l k) : h.Paid f l.prev k :=
  ⟨⟨hp.metric.1, fun a => hl.valid.prev_ready (hp.metric.2 a)⟩, hp.wave,
    hp.price.mono (by gcongr; exact hl.valid.floor_prev l)⟩

theorem bare_F (k : Fuel i) (a θ) :
    freeze ((f.solve .bare k).F a) θ = Raw.E f.oracle.Λ (k.1 a + freeze ((f.solve .bare k).y a) θ) := by
  rw [Furnace.solve_F]
  exact hl.valid.bare _ _

theorem bare_H (k : Fuel i) (a θ) :
    freeze ((f.solve .bare k).H a) θ = Score.Q (k.1 a + freeze ((f.solve .bare k).y a) θ) := by
  rw [Furnace.solve_H]
  exact hl.valid.ray _ _

variable [BoilerTheory]

theorem unique (hp : h.Paid f l k) {y}
    (hy : h.Wave y) (hq : Price (f.oracle.floor l) y)
    (hfix : f.step l k y = y) : y = (f.solve l k).y := by
  apply eq_of_price
  intro p
  have e : Price (p + f.oracle.w) (y - f.step l k y) := by rw [hfix, sub_self]; exact .zero
  exact (hl.robust hp hy hq e).mono (le_sub_iff_add_le.mpr le_rfl)

theorem price_y (hp : h.Paid f l k) : Price (f.oracle.floor l) (f.solve l k).y :=
  (hl.ticket hp).y_price _ hp.price

theorem zero_y (hp : h.Paid f l k) (hz : k.2 = 0) : (f.solve l k).y = 0 :=
  zero_of_price fun p => (hl.ticket hp).y_price p (by rw [hz]; exact .zero)

/-- A generous baseline passage reserve and precision. -/
theorem pass (hp : h.Paid f l k) :
    h.Passes f (f.oracle.floor l / 2) (f.oracle.floor l / 3) (f.solve l k) := by
  have hp' := hl.anchor hp
  apply (hl.ticket hp).pass (div_nonneg (hl.valid.floor_pos l).le (by norm_num))
  · linarith only [hl.valid.floor_large l, hl.valid.pos]
  · intro a
    exact (hp'.H a).mono (by linarith only [hl.valid.floor_large l, hl.valid.pos])

end Hearth.Lit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
