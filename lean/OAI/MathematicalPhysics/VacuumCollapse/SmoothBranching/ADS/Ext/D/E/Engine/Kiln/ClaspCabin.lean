module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnText
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Array
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice

/-!
# The packet cabin

For working *during* positive calendar ages, particularly at a choke.

Part of the axial acquisition (ADS `dann`, F.D8–9). For the secular
channel we need operations on whole families of resonant slots: we
have both fresh launch debt and effects on slots already assigned.
Need to project by incidence (and cut by date!), read out either
metric trace or equation residual, ask about axial frequency. Keep
them all in one currency: engine packets. We'll see that the operations
stay in a good space, and how to translate between such packets and
compact transactions in Penrose variables.

Here: the space (`Cabin`) and basic operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora
open scoped Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {m : Menu} {b : Book} (o : Office b)

/-- Here (fixed spacetime point), all auxiliary angles and oscillator clocks. -/
def Here (X : K4) (p : ℝ) (f : Packet m) : Prop :=
  ∀ a w, Price p (f a (w, X))

def packetSum {σ R : Type} [Reps σ R] [Tabular σ] (f : σ → Packet m) : Packet m :=
  fun a z => ∫ᶻ t, f t a z ∂tabZ σ

def companion (f : Packet m) : Packet m := fun a z => (f a z).map star

def Vault (X : K4) : Prop :=
  b.Lit X ∧ ¬ max (o.a.cartDay X - 0.45) 0 ≺ₖ 1

/-- A space for positive stages in a calendar.
We keep the sky/deck rules, and specialize to support in the lit
region behind the transition. Used either as metric or stress,
or to carry just channels/transverse or base data. Does **not** assume
reality or a slice on metric perturbations.

Used only at valid late ages. -/
structure Cabin (e : Age) (f : Packet b.page) : Prop where
  has : (o.hearth e).Has f
  symm : f.FSymm
  move : b.Moving f
  vault {a z} : f a z ≠ 0 → Vault o z.2

/-- Which E channel: no hard bits, resonant ray, other. -/
inductive Channel (m : Menu)
  | base
  | ray (r : Ray m)
  | other

abbrev Kin (m : Menu) := Set (Channel m)

namespace Kin

def core : Kin m := {.base}

def singleton (r : Ray m) : Kin m := {.ray r}

def rays : Kin m := Set.range Channel.ray

def ret : Kin m := core ∪ rays

def veteran (j : ℕ) : Kin m :=
  core ∪ {c | ∃ r, c = .ray r ∧ r.node.date.val + 1 < j}

def weak (j : ℕ) : Kin m :=
  {c | ∃ r, c = .ray r ∧ r.node.date.val + 1 = j}

def host (j : ℕ) : Kin m :=
  core ∪ {c | ∃ r, c = .ray r ∧ r.node.date.val < j}

def fresh (j : ℕ) : Kin m :=
  {c | ∃ r, c = .ray r ∧ j ≤ r.node.date.val}

end Kin

def channel (e : Code m K) : Channel m :=
  if e = 0 then .base else if e.Single then .ray e.point else .other

abbrev Seats (m : Menu) := PixelSite → Label m → KM

def Packet.seats (f : Packet m) : Seats m :=
  seat (fun z => f z.1 z.2)

def publish (s : Seats m) : Packet m :=
  fun a z => printFilm s (a, z)

/-- Keep full oscillator mean only. -/
def center (f : Packet m) : Packet m :=
  fun a => inert (Clock.mean (f a))

def keep (k : Kin m) (f : Packet m) : Packet m :=
  publish fun d l => if channel l.1 ∈ k then f.seats d l else 0

def pick (l : Label m) (f : Packet m) : Packet m :=
  publish fun d l' => if l' = l then f.seats d l' else 0

open scoped Matrix

/-- Stress reading uses positive absolute Jacobian determinant;
no division by model volume. -/
def assess (p : Axis.Pixel KC) (f : KM) : Fin 2 → KC :=
  fun i => EE.pair (p.h i) ((((|p.jac.det.re| : K) : KC)) • (p.ijac * f * p.ijacᵀ))

/-- Projecting retained channels, at a label. On rays
we read data from the metric or stress, then always encode as metric. -/
def fig (stress : Bool) (X : K4) (e : Code b.page K) (f : KM) : KM :=
  let pixel := o.vignette.view X e
  match channel e with
  | .base => f
  | .ray _ => pixel.emit (if stress then assess pixel f else pixel.label f)
  | .other => 0

def tt (f : Packet b.page) : Packet b.page :=
  publish fun d l => fig o false d.2.2 l.1 (f.seats d l)

def pay (f : Packet b.page) : Packet b.page :=
  publish fun d l => fig o true d.2.2 l.1 (f.seats d l)

def coin (X : K4) (e : Code b.page K) : K :=
  match channel e with
  | .ray _ => o.vignette.coin X e
  | _ => 0

def north (d : PixelSite) (t : K) : PixelSite :=
  (d.1 + Pi.single 1 t, d.2)

def pitch (ζ : K) (s : Seats b.page) : Seats b.page :=
  fun d l => if channel l.1 ∈ Kin.ret then
    fourierCoeffZ (fun t : K => s (north d (2*K.pi/b.mz*t)) l)
      (coin o d.2.2 l.1 / b.mz + ζ)
  else 0

def tone (ζ : K) (f : Packet b.page) : Packet b.page :=
  publish (pitch o ζ f.seats)

/-- Cut out the already-correct axial frequency. -/
def off (f : Packet b.page) : Packet b.page :=
  keep .ret f - tone o 0 f

/-- Already at the given offset (on retained channels). -/
def PureTone (f : Packet b.page) (ζ : K) : Prop :=
  ∀ {l}, CartInt l → channel l.1 ∈ Kin.ret → ∀ d t,
    f.seats (north d t) l =
      KC.phase ((coin o d.2.2 l.1 + ζ*b.mz)*t) • f.seats d l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
