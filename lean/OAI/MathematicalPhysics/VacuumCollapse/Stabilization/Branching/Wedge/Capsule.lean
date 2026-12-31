module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeTaped
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge

open scoped Names

open_stabilization_methods

/-!
# The local playback calculus with parameters

See Hh; V.H–K. These are actual, not formal, families of wedge fields,
equipped with actual variations. A capsule is a fixed local geometry
(the sector in particular), in which we can analyze many packets.

Core operations:

* **Forward**: decode smooth stem + tape + pure increment into a field
  and source with estimates. In particular, very high regularity for
  the source when the increment has high weight; one power cost. The
  cusp cancellations use *stem* slot laws. No global field equation
  required. Zoom limits of the wave operator.
* **Clip**: Given lesser, post-leading weight and a tiny field-equation
  error, improve the weight very far, modulo small errors. Cut away
  the rough part near zero radius to really get high weight, preserving
  error estimates (and getting high *unscaled* derivatives).

Rates fixed. We use all-orders smooth estimates (every standard
differentiation order), possibly with budgeted constants. There's no
meaning here of an expansion converging to arbitrary order for a fixed
member of a family; uniform estimates up to the needed orders suffice.
For example one can have many members for which the functions are *not*
`C^∞`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Estimates joint in parameters -/

structure ParamRegion (B : Budget) (U : Hy (Set X)) : Prop where
  open_ : Ev (IsOpen U)
  cone (p : Hy X) : Ev (p ∈ U) → InterpCone B (fun q => Ev (q ∈ U)) p 1

lemma ParamRegion.ball (B : Budget) (c : Hy X) {r : Hy ℝ}
    (hr : 1 ≲[B] r) :
    ParamRegion B (Metric.ball c r) where
  open_ := .of_forall Metric.isOpen_ball
  cone _ hp := (InterpCone.of_ball hp).scale hr

lemma ParamRegion.ball_const (B : Budget) (c : Hy X) {r : ℝ} (hr : 0 < r) :
    ParamRegion B (Metric.ball c r) :=
  .ball B c (B.of_bound (.of_big (Asymptotics.isBigO_const_const _ hr.ne' _)))

def JointDomain (B : Budget) (U : Hy (Set X)) (D : Hy (Set (V 4)))
    (A : Hy (ℝ → ℝ)) (f : Hy (X → V 4 → E)) : Prop :=
  ∀ p : Hy X, Ev (p ∈ U) → ∀ x : Hy (V 4), Ev (x ∈ D) →
    AllJetAt B (A (x 0)) (fun z => f z.1 z.2) (p, x)

def JointBand (B : Budget) (U : Hy (Set X)) (S : Hy Sector)
    (A : Hy (ℝ → ℝ)) (b : Hy ℝ) (f : Hy (X → V 4 → E)) : Prop :=
  ∀ p : Hy X, Ev (p ∈ U) → ∀ x : Hy (V 4), Ev (x ∈ S.band) →
    AllJetAt B (A (x 0) * S.ρ (sp x) ^ b) (fun z => f z.1 (S.zoom x z.2)) (p, 0)

structure JointPure (B : Budget) (U : Hy (Set X)) (S : Hy Sector)
    (A : Hy (ℝ → ℝ)) (b : Hy ℝ) (f : Hy (X → V 4 → E)) : Prop where
  band : JointBand B U S A b f
  lower : Ev (∀ p ∈ U, EqOn (f p) 0 S.lower)

class JointInterpAPI : Prop where
  /-- Improved value bound at tiny angular radii upgrades all derivatives.
  Leave a standard positive margin. -/
  interp {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      {B : Budget} {U : Hy (Set X)} {S : Hy Sector} {A : Hy (ℝ → ℝ)}
      {b b' : Hy ℝ} {f : Hy (X → V 4 → E)} {ε : ℝ}
      (h : JointPure B U S A b f)
      (hu : ParamRegion B U) (hs : WValid S) (ht : Ev (S.time = univ))
      (ha : Steady A) (hb : b ≲ 1) (hb' : b' ≲ 1)
      (he : 0 < ε)
      (hv : ∀ p : Hy X, Ev (p ∈ U) → ∀ x : Hy (V 4), Ev (x ∈ S.band) →
        S.ρ (sp x) ≺[B] 1 → ‖f p x‖ ≲[B] A (x 0) * S.ρ (sp x) ^ (b' + ε)) :
      JointPure B U S A b' f

namespace JointPure

export JointInterpAPI (interp)
end JointPure

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Specify coefficients separately on the ray (where a sector field
itself may not be defined naturally). -/
def withRay (l l₀ : V 4 → LC ι ℝ) : V 4 → LC ι ℝ :=
  open Classical in
  fun x => if sp x = 0 then l₀ x else l x

structure JointZoom (B : Budget) (U : Hy (Set X)) (S : Hy Sector) (A : Hy (ℝ → ℝ))
    (δ : Hy ℝ) (l : Hy (X → V 4 → LC ι ℝ)) : Prop where
  slice (p : Hy X) : Ev (p ∈ U) → Zoom B S A δ (l p)
  red (p : Hy X) (t : Hy ℝ) : Ev (p ∈ U) → Ev (t ∈ S.time) →
    AllJetAt B (A t) (fun z => redLC (l z.1) z.2) (p, t)
  error {p : Hy X} {q : Hy ℝ} {x : Hy (V 4)} : Ev (p ∈ U) → ZoomAt S q x →
    AllJetAt B (A (x 0) * S.r.d q (x 0) ^ δ)
      (fun z => S.r.zLC q (l z.1) z.2 - topLC S.r (l z.1) z.2) (p, x)

end

/-! ## Capsule and packets -/

structure Capsule where
  S : Sector
  cut : ℝ
  P : ℝ

namespace Capsule

variable {θ : Turf}
local notation "FF" => V 4 → Ten ℝ

/-- The input contains a smooth stem; the tape consists of actual
playback pages (not extra primitives). Also used for variation data. -/
structure Packet (θ : Turf) where
  i : Cusp.Input θ
  tape : ℤ → Page

namespace Packet

variable (g v : Packet θ)

abbrev stem : FF := g.i.u.uncurry
abbrev chart : V 4 → V 4 := Frame.chart g.i.frame
abbrev inv : V 4 → V 4 := Frame.unchart g.i.frame

/-- Chart variation. -/
def move (v : Packet θ) (x : V 4) : V 4 :=
  tx 0 ((v.i.frame (x 0)).X (sp x))

/-- Chart velocity in aligned coordinates. -/
def vel (x : V 4) : V 4 :=
  fderiv ℝ g.inv (g.chart x) (v.move x)

def walk (f : V 4 → E) (x : V 4) : E :=
  fderiv ℝ f x (g.vel v x)

def inputWith (u : FF) : Cusp.Input θ :=
  (g.i.r, g.i.s, fun t y => u (tx t y), g.i.q)

/-- Residual in Eulerian coordinates. -/
def raw (u : FF) (y : V 4) : Ten ℝ :=
  Reduced.form.resid (g.i.env y, j2 u y)

/-- Aligned residual. -/
def resid (u : FF) : FF :=
  g.raw u ∘ g.chart

/-- Residual variation in Eulerian coordinates, holding settings fixed. -/
def draw (u du : FF) (y : V 4) : Ten ℝ :=
  fderiv ℝ Reduced.form.resid (g.i.env y, j2 u y) (0, j2 du y)

/-- Variation of aligned residual. -/
def dresid (u du : FF) : FF :=
  fun x => g.draw u du (g.chart x) + fderiv ℝ (g.raw u) (g.chart x) (v.move x)

/-- Stem source. -/
abbrev F₀ : FF := g.resid g.stem

abbrev dF₀ : FF := g.dresid v g.stem v.stem

end Packet

variable (c : Capsule)

section
variable [Cusp.Engine] (g v : Packet θ) (h k : FF)

/-- Playback term. -/
abbrev cusp : FF :=
  (g.i.play c.cut c.P g.tape).uncurry

abbrev dcusp : FF :=
  (g.i.dplay v.i c.cut c.P g.tape v.tape).uncurry

/-- Decoded field. `h` is in aligned coordinates. -/
def wave : FF :=
  g.stem + c.cusp g + h ∘ g.inv

/-- Variation of the field. `k` is the variation of aligned `h`. -/
def dwave : FF :=
  v.stem + c.dcusp g v + (k - g.walk v h) ∘ g.inv

abbrev F : FF :=
  g.resid (c.wave g h)

abbrev dF : FF :=
  g.dresid v (c.wave g h) (c.dwave g v h k)

abbrev waveInput : Cusp.Input θ := g.inputWith (c.wave g h)
abbrev dwaveInput : Cusp.Input θ := v.inputWith (c.dwave g v h k)

end

abbrev lead := c.S.r.m

def start (θ : Turf) := c.lead + 0.14 * θ.α

/-- Joint bounds on a family of tapes, with possible external amplitude.
The amplitude must work for *all* tape indices; in particular for an
exponential amplitude with nonzero exponent this can be met with zero tape. -/
structure Tapes (B : Budget) (U : Hy (Set X)) (A : Hy (ℝ → ℝ))
    (r : Hy (X → ℤ → Page)) : Prop where
  box : ∃ R : ℝ, 0 < R ∧ Ev (∀ p ∈ U, ∀ j, tsupport (r p j) ⊆ Page.box R)
  clears : Ev (∀ p ∈ U, ∀ j, Clears c.S.r c.S.lo (r p j))
  joint (p : Hy X) : Ev (p ∈ U) → ∀ (j : Hy ℤ) (y : Hy (V 3)) (t : Hy ℝ),
    AllJetAt B (A t) (fun z => r z.1 j z.2) (p, y)

variable [Cusp.Engine]

/-- Families with regular stem and data, and the slot law at the stem.
`B` allows losses for the tape only. -/
structure Ready (B : Budget) (U : Hy (Set X)) (g : Hy (X → Packet θ)) : Prop where
  valid : θ.Valid
  sector : c.S.Valid
  time : c.S.time = univ
  rates : Ev (∀ p ∈ U, (g p).i.r = c.S.r)
  period : 0 < c.P
  region : ParamRegion B U
  well : Ev (∀ p ∈ U, (g p).i.Well c.cut univ)
  law : Ev (∀ p ∈ U, (g p).i.Law univ)
  frames : ∃ K : Set (Frame.Slot θ.a), IsCompact K ∧
    (∀ s ∈ K, s.OK ∧ s.X '' Metric.closedBall 0 c.cut ⊆ Metric.ball 0 0.12) ∧
    Ev (∀ p ∈ U, ∀ t, (g p).i.frame t ∈ K)
  safe : ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ u ∈ K, Reduced.Good u) ∧
    Ev (∀ p ∈ U, ∀ x : V 4, x ∈ c.S.domain ∨ sp x = 0 → (g p).stem ((g p).chart x) ∈ K)
  /-- Central copy. -/
  central : Ev (∀ p ∈ U, ∀ x ∈ c.S.domain, ‖sp ((g p).chart x)‖ ≤ 0.4)
  slots (p : Hy X) : Ev (p ∈ U) → ∀ t : Hy ℝ,
    AllJetAt .base 1 (fun z => (g z.1).i.q z.2) (p, t)
  settings : JointDomain .base U univ 1 (fun p => (g p).i.s.uncurry)
  stem : JointDomain .base U univ 1 (fun p => (g p).stem)
  tapes : c.Tapes B U 1 (fun p => (g p).tape)

structure Variation (B : Budget) (U : Hy (Set X)) (A : Hy (ℝ → ℝ))
    (g v : Hy (X → Packet θ)) : Prop where
  steady : Steady A
  rates : Ev (∀ p ∈ U, (v p).i.r = 0)
  settings : Ev (∀ p ∈ U, (v p).i.s = 0)
  law : Ev (∀ p ∈ U, (g p).i.DLaw (v p).i univ)
  slots (p : Hy X) : Ev (p ∈ U) → ∀ t : Hy ℝ,
    AllJetAt B (A t) (fun z => (v z.1).i.q z.2) (p, t)
  stem : JointDomain B U univ A (fun p => (v p).stem)
  tapes : c.Tapes B U A (fun p => (v p).tape)

/-- Compactness of the decoded field, on the sector. -/
def Safe (U : Hy (Set X)) (g : Hy (X → Packet θ)) (h : Hy (X → FF)) : Prop :=
  ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ u ∈ K, Reduced.Good u) ∧
    Ev (∀ p ∈ U, ∀ x ∈ c.S.domain, c.wave (g p) (h p) ((g p).chart x) ∈ K)

/-! ## Forward playback and residual estimates -/

/-- Playback bounds for a field `f` along the chart `g`. -/
structure Ripple (B : Budget) (U : Hy (Set X)) (A : Hy (ℝ → ℝ)) (b : ℝ)
    (g : Hy (X → Packet θ)) (f : Hy (X → FF)) : Prop where
  global_ (p : Hy X) : Ev (p ∈ U) → ∀ x : Hy (V 4),
    JetAt B (θ.S - 40) (A (x 0)) (fun z => f z.1 z.2) (p, x)
  away (p : Hy X) : Ev (p ∈ U) → ∀ x : Hy (V 4), Ev (‖sp x‖ ≤ 0.5) →
    1 ≲[B] ‖x - (g p).i.tip (x 0)‖ →
    AllJetAt B (A (x 0)) (fun z => f z.1 z.2) (p, x)
  pure : JointPure B U c.S A b (fun p => f p ∘ (g p).chart)

local notation "δ" => 0.44 * θ.α
local notation "H" => (θ.prominence : ℝ)

structure Forward (B : Budget) (U : Hy (Set X)) (g : Hy (X → Packet θ)) : Prop where
  ripple : c.Ripple B U 1 c.lead g (fun p => c.cusp (g p))
  F₀ : JointDomain B U c.S.domain 1 (fun p => (g p).F₀)
  zoom₀ : JointZoom B U c.S 1 δ (fun p => (g p).i.alc)
  unit (p : Hy X) : Ev (p ∈ U) → ∀ t : Hy ℝ, indC (g p).i.alc t ≐ 1
  zoom {h : Hy (X → FF)}
      (hh : JointPure B U c.S 1 c.lead h)
      (hs : c.Safe U g h) :
      JointZoom B U c.S 1 δ
        (fun p => withRay (c.waveInput (g p) (h p)).alc (g p).i.alc)
  high {h : Hy (X → FF)}
      (hh : JointPure B U c.S 1 (H + 4) h)
      (hs : c.Safe U g h) :
      JointPure B U c.S 1 (H + 3)
        (fun p => c.F (g p) (h p) - (g p).F₀)

/-- Variation of playback *in aligned coordinates*. -/
def followCusp (g v : Packet θ) (x : V 4) : Ten ℝ :=
  c.dcusp g v (g.chart x) + fderiv ℝ (c.cusp g) (g.chart x) (v.move x)

structure ForwardD (B : Budget) (U : Hy (Set X)) (A : Hy (ℝ → ℝ))
    (g v : Hy (X → Packet θ)) : Prop where
  ripple : c.Ripple B U A (c.lead - 1) g (fun p => c.dcusp (g p) (v p))
  follow : JointPure B U c.S A c.lead (fun p => c.followCusp (g p) (v p))
  vel : JointDomain B U c.S.domain A (fun p => (g p).vel (v p))
  F₀ : JointDomain B U c.S.domain A (fun p => (g p).dF₀ (v p))
  zoom₀ : JointZoom B U c.S A δ (fun p => (g p).i.dalc (v p).i)
  zoom {h k : Hy (X → FF)}
      (hh : JointPure B U c.S 1 c.lead h)
      (hk : JointPure B U c.S A (c.lead - 1) k)
      (hs : c.Safe U g h) :
      JointZoom B U c.S A δ
        (fun p => withRay
          ((c.waveInput (g p) (h p)).dalc (c.dwaveInput (g p) (v p) (h p) (k p)))
          ((g p).i.dalc (v p).i))
  high {h k : Hy (X → FF)}
      (hh : JointPure B U c.S 1 (H + 4) h)
      (hk : JointPure B U c.S A θ.prominence k)
      (hs : c.Safe U g h) :
      JointPure B U c.S A (H - 1)
        (fun p => c.dF (g p) (v p) (h p) (k p) - (g p).dF₀ (v p))

class ForwardAPI : Prop where
  forward {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {θ : Turf} {c : Capsule} {B : Budget} {U : Hy (Set X)} {g : Hy (X → Packet θ)}
      (hg : c.Ready B U g) :
      c.Forward B U g
  forwardD {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {θ : Turf} {c : Capsule} {B : Budget} {U : Hy (Set X)} {A : Hy (ℝ → ℝ)}
      {g v : Hy (X → Packet θ)}
      (hg : c.Ready B U g)
      (hv : c.Variation B U A g v) :
      c.ForwardD B U A g v

namespace Ready

export ForwardAPI (forward forwardD)
end Ready

/-! ## Clipping

`trim` only touches the sector field `h` at very small radius `ρ ≤ 2d`.
Under a spectral gap, it improves the weight, and we achieve very high
unscaled regularity for both the field-minus-cusp and the residual.
-/

/-- Near a damped periodic input at the tips (for spectral gap). -/
def Tracks (U : Hy (Set X)) (g : Hy (X → Packet θ)) : Prop :=
  ∃ i : Cusp.Input θ, i.r = c.S.r ∧ i.Reg c.cut univ ∧ i.QClass (Cusp.buffer θ) univ ∧
    i.Periodic c.P ∧ i.Law univ ∧ i.Damped c.P ∧
    ∀ p : Hy X, Ev (p ∈ U) → Cusp.Like univ (g p).i i

/-- Replace `h` by a given high-weight increment `h₀` at small radius. -/
def trim (d : ℝ) (h h₀ : FF) (x : V 4) : Ten ℝ :=
  h x - Real.smoothTransition (2 - c.S.ρ (sp x) / d) • (h x - h₀ x)

abbrev trimEach (d : ℝ) (h h₀ : X → FF) : X → FF :=
  fun p => c.trim d (h p) (h₀ p)

/-- Additional bound on growth towards the past. -/
def Mild (θ : Turf) (A : Hy (ℝ → ℝ)) : Prop :=
  ∀ s t : Hy ℝ, Ev (s ≤ t) → A s ≲ A t * Real.exp (0.04 * θ.α * c.S.r.κ * (t - s))

/-- Torque hypotheses, shared by base and variation. The untrimmed source
`R` is targeting `f` with errors much smaller than the trimming scale. -/
structure Torque (θ : Turf) (B : Budget) (U : Hy (Set X)) (A : Hy (ℝ → ℝ))
    (d : Hy ℝ) (b : ℝ) (h h₀ R f : Hy (X → FF)) : Prop where
  pos : Ev (0 < d)
  tiny : d ≺[B] 1
  low : JointPure B U c.S A (c.start θ) h
  high : JointPure B U c.S A b h₀
  target : JointDomain B U c.S.domain A f
  lower (n : ℕ) : JointDomain B U c.S.lower (fun t => d ^ n * A t) (R - f)
  band (n : ℕ) : JointBand B U c.S (fun t => d ^ n * A t) (-10) (R - f)

/-- Untrimmed sources. -/
abbrev R (g : X → Packet θ) (h : X → FF) : X → FF :=
  fun p => c.F (g p) (h p)

abbrev dR (g v : X → Packet θ) (h k : X → FF) : X → FF :=
  fun p => c.dF (g p) (v p) (h p) (k p)

structure Trimmed (θ : Turf) (B : Budget) (U : Hy (Set X)) (A : Hy (ℝ → ℝ))
    (d : Hy ℝ) (b : ℝ) (h h' R' f : Hy (X → FF)) : Prop where
  high : JointPure B U c.S A b h'
  change : JointPure B U c.S (fun t => d ^ (0.01 * θ.α) * A t)
    (c.lead + 0.1 * θ.α) (h' - h)
  close (p : Hy X) : Ev (p ∈ U) → ∀ x : Hy (V 4), Ev (x ∈ c.S.domain) →
    let r : Hy (X × V 4 → Ten ℝ) := (fun z => (R' - f) z.1 z.2)
    let n : ℕ := θ.prominence - 10
    Ev (ContDiffAt ℝ n r (p, x)) ∧ jnorm n r (p, x) ≺[B] A (x 0)

structure Tack (B : Budget) (U : Hy (Set X)) (g : Hy (X → Packet θ))
    (d : Hy ℝ) (h h₀ f : Hy (X → FF)) : Prop where
  ready : c.Ready B U g
  tracks : c.Tracks U g
  torque : c.Torque θ B U 1 d (H + 4) h h₀ (c.R g h) f

structure TackD (B : Budget) (U : Hy (Set X)) (A : Hy (ℝ → ℝ))
    (g v : Hy (X → Packet θ)) (h : Hy (X → FF))
    (d' : Hy ℝ) (k k₀ df : Hy (X → FF)) : Prop where
  variation : c.Variation B U A g v
  mild : c.Mild θ A
  torque : c.Torque θ B U A d' H k k₀ (c.dR g v h k) df

class ClipAPI : Prop where
  trimmed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {θ : Turf} {c : Capsule} {B : Budget} {U : Hy (Set X)} {g : Hy (X → Packet θ)}
      {d : Hy ℝ} {h h₀ f : Hy (X → FF)}
      (hg : c.Tack B U g d h h₀ f) :
      let h' : Hy (X → FF) := c.trimEach d h h₀
      c.Trimmed θ B U 1 d (θ.prominence + 4) h h' (c.R g h') f
  /-- Tangent may need a larger trimming radius than the base. -/
  trimmedD {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {θ : Turf} {c : Capsule} {B : Budget} {U : Hy (Set X)} {A : Hy (ℝ → ℝ)}
      {g v : Hy (X → Packet θ)}
      {d d' : Hy ℝ} {h h₀ f k k₀ df : Hy (X → FF)}
      (hg : c.Tack B U g d h h₀ f)
      (hv : c.TackD B U A g v h d' k k₀ df)
      (hle : Ev (d ≤ d')) :
      let h' : Hy (X → FF) := c.trimEach d h h₀
      let k' : Hy (X → FF) := c.trimEach d' k k₀
      c.Trimmed θ B U A d' θ.prominence k k' (c.dR g v h' k') df

namespace Tack

export ClipAPI (trimmed trimmedD)
end Tack

/-! ## Elementary identities -/

section
omit [Cusp.Engine]
namespace Packet

variable {g : Packet θ} (v : Packet θ) {x : V 4}

lemma fderiv_comp_inv_move (hq : DifferentiableAt ℝ g.i.frame (x 0))
    (ho : (g.i.frame (x 0)).OK)
    {f : V 4 → E} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (f ∘ g.inv) (g.chart x) (v.move x) = g.walk v f x := by
  have hid : Frame.unchart g.i.frame (g.chart x) = x := Frame.unchart_chart ho
  rw [fderiv_comp _ (by rwa [hid]) (Frame.diff_unchart (z := g.chart x) hq ho), hid]
  rfl

lemma walk_comp_chart (hq : DifferentiableAt ℝ g.i.frame (x 0))
    (ho : ∀ t, (g.i.frame t).OK)
    {f : V 4 → E} (hf : DifferentiableAt ℝ f (g.chart x)) :
    g.walk v (f ∘ g.chart) x = fderiv ℝ f (g.chart x) (v.move x) := by
  rw [← fderiv_comp_inv_move v hq (ho _) (hf.comp _ (Frame.diff_chart hq))]
  have he : (f ∘ g.chart) ∘ g.inv = f :=
    funext fun _ => congrArg f (Frame.chart_unchart (ho _))
  rw [he]

lemma dresid_eq (hq : DifferentiableAt ℝ g.i.frame (x 0))
    (ho : ∀ t, (g.i.frame t).OK)
    {u : FF} (du : FF) (hr : DifferentiableAt ℝ (g.raw u) (g.chart x)) :
    g.dresid v u du x =
      g.draw u du (g.chart x) + g.walk v (g.resid u) x := by
  rw [dresid, resid, walk_comp_chart v hq ho hr]

lemma inputWith_u (g : Packet θ) (u : FF) :
    (g.inputWith u).u.uncurry = u :=
  funext fun x => congrArg u (tx_sp x)

end Packet
end

lemma wave_chart {g : Packet θ} (h : FF) {x : V 4} (ho : (g.i.frame (x 0)).OK) :
    c.wave g h (g.chart x) = (g.stem + c.cusp g) (g.chart x) + h x := by
  have he : g.inv (g.chart x) = x := Frame.unchart_chart ho
  rw [wave, Pi.add_apply, Function.comp_apply, he]

lemma dwave_chart {g : Packet θ} (v : Packet θ) (h k : FF) {x : V 4}
    (ho : (g.i.frame (x 0)).OK) :
    c.dwave g v h k (g.chart x) =
      (v.stem + c.dcusp g v) (g.chart x) + (k - g.walk v h) x := by
  have he : g.inv (g.chart x) = x := Frame.unchart_chart ho
  rw [dwave, Pi.add_apply, Function.comp_apply, he]

/-- Adding `h` to the aligned field just adds `k` to the aligned variation. -/
lemma follow_wave {g : Packet θ} (v : Packet θ) {h : FF} (k : FF) {x : V 4}
    (hq : DifferentiableAt ℝ g.i.frame (x 0)) (ho : (g.i.frame (x 0)).OK)
    (hw : DifferentiableAt ℝ (g.stem + c.cusp g) (g.chart x))
    (hh : DifferentiableAt ℝ h x) :
    c.dwave g v h k (g.chart x) + fderiv ℝ (c.wave g h) (g.chart x) (v.move x) =
      ((v.stem + c.dcusp g v) (g.chart x)
        + fderiv ℝ (g.stem + c.cusp g) (g.chart x) (v.move x)) + k x := by
  have hi : DifferentiableAt ℝ g.inv (g.chart x) :=
    Frame.diff_unchart (z := g.chart x) hq ho
  have he : g.inv (g.chart x) = x := Frame.unchart_chart ho
  have hd : DifferentiableAt ℝ h (g.inv (g.chart x)) := he.symm ▸ hh
  rw [c.dwave_chart v h k ho, wave, fderiv_add hw (hd.comp _ hi),
    add_apply, Packet.fderiv_comp_inv_move v hq ho hh, Pi.sub_apply]
  abel

section
omit [Cusp.Engine]
variable {d : ℝ} {x : V 4}

lemma trim_eq_left (hd : 0 < d) (h h₀ : FF) (hx : 2 * d ≤ c.S.ρ (sp x)) :
    c.trim d h h₀ x = h x := by
  rw [trim, Real.smoothTransition.zero_iff_nonpos.mpr
    (sub_nonpos.mpr ((le_div_iff₀ hd).mpr hx)), zero_smul, sub_zero]

lemma trim_eq_right (hd : 0 < d) (h h₀ : FF) (hx : c.S.ρ (sp x) ≤ d) :
    c.trim d h h₀ x = h₀ x := by
  rw [trim, Real.smoothTransition.one_of_one_le
    (by linarith [(div_le_one hd).mpr hx]), one_smul, sub_sub_cancel]

lemma trim_eq_of_eq {h h₀ : FF} (hx : h x = h₀ x) :
    c.trim d h h₀ x = h x := by
  rw [trim, hx, sub_self, smul_zero, sub_zero]

lemma Mild.exp (θ : Turf) {ν C : Hy ℝ}
    (hν : Ev (-(0.04 * θ.α * c.S.r.κ) ≤ ν)) :
    c.Mild θ (fun t => C * Real.exp (ν * t)) := by
  intro s t hst
  simp only [mul_assoc]
  apply Bound.mul (.refl _)
  apply Bound.of_le (.of_forall (Real.exp_pos _).le)
  filter_upwards [hst, hν] with _ hst hν
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hν (sub_nonneg.mpr hst)]

end
end Capsule

/-! ## Basic operations on families -/

variable {B B' : Budget} {U : Hy (Set X)} {D : Hy (Set (V 4))} {S : Hy Sector}
variable {A A' : Hy (ℝ → ℝ)} {b b' : Hy ℝ} {p : Hy X}
variable {f g : Hy (X → V 4 → E)}

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y : Hy Y} {a : Hy ℝ}

lemma jet_slice {F : Hy (X × Y → E)} (h : AllJetAt B a F (p, y)) :
    AllJetAt B a (fun z => F (p, z)) y :=
  AllJetAt.comp_centered h (.prodMk (by simpa using AllJetAt.zero) jet_sub_id)

lemma jet_const_family (p : Hy X) {F : Hy (Y → E)} (h : AllJetAt B a F y) :
    AllJetAt B a (fun z => F z.2) (p, y) :=
  AllJetAt.comp_centered h jet_sub_id.snd

end

lemma ParamRegion.mono_budget (h : ParamRegion B U) (hle : B ≤ B') :
    ParamRegion B' U where
  open_ := h.open_
  cone p hp := by
    refine ⟨hp, fun r hr hrp => ?_⟩
    obtain ⟨x, hx, h⟩ := (h.cone p hp).sub r (fun h => hr (h.mono hle)) hrp
    exact ⟨x, hx.mono hle, h⟩

namespace JointDomain

lemma slice (h : JointDomain B U D A f) (hp : Ev (p ∈ U)) : WSmooth B D A (f p) :=
  fun x hx => jet_slice (h p hp x hx)

lemma of_const {f : Hy (V 4 → E)} (h : WSmooth B D A f) :
    JointDomain B U D A (fun _ => f) :=
  fun p _ x hx => jet_const_family p (h x hx)

lemma mono_budget (h : JointDomain B U D A f) (hle : B ≤ B') :
    JointDomain B' U D A f :=
  fun p hp x hx => (h p hp x hx).mono_budget hle

lemma zero : JointDomain B U D A (fun _ _ => (0 : E)) :=
  fun _ _ _ _ => AllJetAt.zero

lemma add (hf : JointDomain B U D A f) (hg : JointDomain B U D A g) :
    JointDomain B U D A (f + g) :=
  fun p hp x hx => (hf p hp x hx).add (hg p hp x hx)

lemma sub (hf : JointDomain B U D A f) (hg : JointDomain B U D A g) :
    JointDomain B U D A (f - g) :=
  fun p hp x hx => (hf p hp x hx).sub (hg p hp x hx)

lemma mono (h : JointDomain B U D A f)
    (hle : ∀ x : Hy (V 4), Ev (x ∈ D) → A (x 0) ≲[B] A' (x 0)) :
    JointDomain B U D A' f :=
  fun p hp x hx => (h p hp x hx).mono (hle x hx)

lemma restrict (h : JointDomain B U D A f)
    {D' : Hy (Set (V 4))} (hsub : Ev (D' ⊆ D)) :
    JointDomain B U D' A f :=
  fun p hp x hx => h p hp x ((hsub.and hx).mono fun h => h.1 h.2)

lemma congr (h : JointDomain B U D A f)
    (hu : Ev (IsOpen U)) (hd : Ev (IsOpen D))
    (he : Ev (∀ p ∈ U, EqOn (g p) (f p) D)) :
    JointDomain B U D A g := by
  intro p hp x hx
  refine (h p hp x hx).congr ?_
  filter_upwards [he, hu, hd, hp, hx] with _ he hu hd hp hx
  filter_upwards [(hu.prod hd).eventually_mem ⟨hp, hx⟩] with z hz using he _ hz.1 hz.2

end JointDomain

namespace JointBand

lemma slice (h : JointBand B U S A b f) (hp : Ev (p ∈ U)) : WBand B S A b (f p) :=
  fun x hx => jet_slice (h p hp x hx)

lemma of_const {f : Hy (V 4 → E)} (h : WBand B S A b f) :
    JointBand B U S A b (fun _ => f) :=
  fun p _ x hx => jet_const_family p (h x hx)

lemma mono_budget (h : JointBand B U S A b f) (hle : B ≤ B') :
    JointBand B' U S A b f :=
  fun p hp x hx => (h p hp x hx).mono_budget hle

lemma zero : JointBand B U S A b (fun _ _ => (0 : E)) :=
  fun _ _ _ _ => AllJetAt.zero

lemma add (hf : JointBand B U S A b f) (hg : JointBand B U S A b g) :
    JointBand B U S A b (f + g) :=
  fun p hp x hx => (hf p hp x hx).add (hg p hp x hx)

lemma sub (hf : JointBand B U S A b f) (hg : JointBand B U S A b g) :
    JointBand B U S A b (f - g) :=
  fun p hp x hx => (hf p hp x hx).sub (hg p hp x hx)

lemma mono (h : JointBand B U S A b f)
    (hle : ∀ t : Hy ℝ, Ev (t ∈ S.time) → A t ≲[B] A' t) :
    JointBand B U S A' b f :=
  fun p hp x hx => (h p hp x hx).mono (.mul (hle _ (hx.mono fun h => h.1.1)) .rfl)

lemma mono_b (h : JointBand B U S A b f) (hs : WValid S) (hle : Ev (b' ≤ b)) :
    JointBand B U S A b' f := by
  intro p hp x hx
  refine (h p hp x hx).mono (.mul .rfl (.of_abs_le ?_))
  filter_upwards [hs.valid, hx, hle] with _ hs hx hle
  have hpos := hs.ρ_pos hx
  rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  exact Real.rpow_le_rpow_of_exponent_ge hpos (hs.ρ_lt_one_band hx).le hle

lemma congr (h : JointBand B U S A b f)
    (hu : Ev (IsOpen U)) (hs : WValid S)
    (he : Ev (∀ p ∈ U, EqOn (g p) (f p) S.domain)) :
    JointBand B U S A b g := by
  intro p hp x hx
  refine (h p hp x hx).congr ?_
  filter_upwards [he, hu, hs.valid, hp, hx] with _ he hu hs hp hx
  have hz : IsOpen ((S.zoom x) ⁻¹' S.domain) :=
    hs.isOpen_domain.preimage ((S.contDiff_zoom (n := 0) x).continuous)
  have hz0 : S.zoom x 0 ∈ S.domain := by simpa using hx.1
  filter_upwards [(hu.prod hz).eventually_mem ⟨hp, hz0⟩] with z hz using he _ hz.1 hz.2

private lemma jet_clm {a : Hy ℝ} {k : Hy ℕ} {y : Hy X}
    (L : Hy (X →L[ℝ] X)) {F : Hy (X → E)}
    (h : JetAt B k a F (L y)) :
    JetAt B k (max 1 ‖L‖ ^ k * a) (fun z => F (L z)) y :=
  .of_bound (.mul .rfl h.bound)
    (h.cd.mono fun h => ⟨h.comp y L.contDiff.contDiffAt, jnorm_comp_clm L h⟩)

private def unscale (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Sector) (x : V 4) : X × V 4 →L[ℝ] X × V 4 :=
  (ContinuousLinearMap.fst ..).prod
    ((S.r.scaleL (S.ρ (sp x))⁻¹).comp (ContinuousLinearMap.snd ..))

private lemma unscale_bound {S : Sector} (hs : S.Valid) {x : V 4} (hx : x ∈ S.band) :
    max 1 ‖unscale X S x‖ ≤ (S.ρ (sp x))⁻¹ := by
  have hi := (one_le_inv₀ (hs.ρ_pos hx)).mpr (hs.ρ_lt_one_band hx).le
  have h0 := zero_le_one.trans hi
  refine max_le hi ((unscale X S x).opNorm_le_bound h0 fun z => ?_)
  rw [Prod.norm_def]
  refine max_le ((norm_fst_le z).trans <| le_mul_of_one_le_left (norm_nonneg _) hi) ?_
  exact ((S.r.scaleL _).le_opNorm z.2).trans <| mul_le_mul
    ((hs.weights.norm_scaleL (inv_pos.mpr (hs.ρ_pos hx))).trans (max_le le_rfl hi))
    (norm_snd_le z) (norm_nonneg _) h0

/-- Removing a zoom costs at most one power per derivative. -/
lemma jet_unzoom {x : Hy (V 4)} {a : Hy ℝ} {k : Hy ℕ}
    (hs : WValid S) (hx : Ev (x ∈ S.band))
    (h : JetAt B k a (fun z => f z.1 (S.zoom x z.2)) (p, 0)) :
    JetAt B k (a / S.ρ (sp x) ^ k) (fun z => f z.1 z.2) (p, x) := by
  let L : Hy (X × V 4 →L[ℝ] X × V 4) := unscale X S x
  have hc := jet_clm L (y := (0, -x) + (p, x))
    (h.congr_point (.of_forall (by simp [L, unscale])))
  refine ((hc.comp_add_left (0, -x)).mono (.of_abs_le ?_)).congr ?_
  · filter_upwards [hs.valid, hx] with _ hs hx
    rw [div_eq_inv_mul, ← inv_pow, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (pow_nonneg (le_max_of_le_left zero_le_one) _)]
    exact (pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
      (unscale_bound hs hx) k).trans (le_abs_self _)
  · filter_upwards [hs.valid, hx] with _ hs hx
    apply Eventually.of_forall
    intro z
    change f z.1 z.2 =
      f (0 + z.1) (S.zoom x ((S.r.scaleL (S.ρ (sp x))⁻¹) (-x + z.2)))
    rw [zero_add, Sector.zoom_def, Frame.Rates.scaleL_scaleL_inv _ (hs.ρ_pos hx),
      add_neg_cancel_left]

lemma jet (h : JointBand B U S A b f) (hs : WValid S) (k : ℕ)
    (hp : Ev (p ∈ U)) {x : Hy (V 4)} (hx : Ev (x ∈ S.band)) :
    JetAt B k (A (x 0) * S.ρ (sp x) ^ (b - k)) (fun z => f z.1 z.2) (p, x) :=
  (jet_unzoom hs hx (h p hp x hx k)).mono (.of_ev_eq <| (hs.rho_pos hx).mono fun hpos => by
    rw [Real.rpow_sub hpos, Real.rpow_natCast, ← mul_div_assoc])

end JointBand

namespace JointPure

lemma slice (h : JointPure B U S A b f) (hp : Ev (p ∈ U)) :
    WPure B S A b (f p) :=
  ⟨h.band.slice hp, (h.lower.and hp).mono fun h => h.1 p h.2⟩

lemma of_const {f : Hy (V 4 → E)} (h : WPure B S A b f) :
    JointPure B U S A b (fun _ => f) :=
  ⟨.of_const h.band, h.lower.mono fun h _ _ => h⟩

lemma mono_budget (h : JointPure B U S A b f) (hle : B ≤ B') :
    JointPure B' U S A b f :=
  ⟨h.band.mono_budget hle, h.lower⟩

lemma mono (h : JointPure B U S A b f)
    (hle : ∀ t : Hy ℝ, Ev (t ∈ S.time) → A t ≲[B] A' t) :
    JointPure B U S A' b f :=
  ⟨h.band.mono hle, h.lower⟩

lemma mono_b (h : JointPure B U S A b f) (hs : WValid S) (hle : Ev (b' ≤ b)) :
    JointPure B U S A b' f :=
  ⟨h.band.mono_b hs hle, h.lower⟩

lemma congr (h : JointPure B U S A b f)
    (hu : Ev (IsOpen U)) (hs : WValid S)
    (he : Ev (∀ p ∈ U, EqOn (g p) (f p) S.domain)) :
    JointPure B U S A b g := by
  refine ⟨h.band.congr hu hs he, ?_⟩
  filter_upwards [hs.valid, he, h.lower] with _ hs he h p hp x hx
  exact (he p hp (hs.lower_subset hx)).trans (h p hp hx)

lemma zero : JointPure B U S A b (fun _ _ => (0 : E)) :=
  ⟨.zero, .of_forall fun _ _ _ _ => rfl⟩

lemma add (hf : JointPure B U S A b f) (hg : JointPure B U S A b g) :
    JointPure B U S A b (f + g) := by
  refine ⟨hf.band.add hg.band, ?_⟩
  filter_upwards [hf.lower, hg.lower] with _ hf hg p hp x hx
  rw [Pi.add_apply, Pi.add_apply, hf p hp hx, hg p hp hx, Pi.zero_apply, zero_add]

lemma sub (hf : JointPure B U S A b f) (hg : JointPure B U S A b g) :
    JointPure B U S A b (f - g) := by
  refine ⟨hf.band.sub hg.band, ?_⟩
  filter_upwards [hf.lower, hg.lower] with _ hf hg p hp x hx
  rw [Pi.sub_apply, Pi.sub_apply, hf p hp hx, hg p hp hx, Pi.zero_apply, sub_self]

lemma lower_germ (h : JointPure B U S A b f)
    (hu : Ev (IsOpen U)) (hs : WValid S)
    (hp : Ev (p ∈ U)) {x : Hy (V 4)} (hx : Ev (x ∈ S.lower)) :
    Ev ((fun z => f z.1 z.2) =ᶠ[𝓝 (p, x)] fun _ => 0) := by
  filter_upwards [h.lower, hu, hs.valid, hp, hx] with _ h hu hs hp hx
  filter_upwards [(hu.prod hs.isOpen_lower).eventually_mem ⟨hp, hx⟩] with z hz using h _ hz.1 hz.2

lemma jet (h : JointPure B U S A b f)
    (hu : Ev (IsOpen U)) (hs : WValid S)
    (k : ℕ) (hk : Ev (↑k ≤ b))
    (hp : Ev (p ∈ U)) {x : Hy (V 4)} (hx : Ev (x ∈ S.domain)) :
    JetAt B k (A (x 0)) (fun z => f z.1 z.2) (p, x) := by
  rcases domain_cases hx with hx | hx
  · exact .congr .zero (h.lower_germ hu hs hp hx)
  · simpa only [sub_self, Real.rpow_zero, mul_one] using
      (h.band.mono_b hs hk).jet hs k hp hx

end JointPure

lemma JointBand.pd (h : JointBand B U S A b f) (hs : WValid S) (i : Fin 4) :
    JointBand B U S A (b - S.r.weight4 i) (fun p => SmoothBranching.pd i (f p)) := by
  intro p hp x hx
  refine (pd_band_pair hs hx i (h p hp x hx)).mono (.of_ev_eq ?_)
  exact (hs.rho_pos hx).mono fun hpos => by
    rw [Real.rpow_sub hpos, ← mul_div_assoc]

lemma JointPure.pd (h : JointPure B U S A b f) (hs : WValid S) (i : Fin 4) :
    JointPure B U S A (b - S.r.weight4 i) (fun p => SmoothBranching.pd i (f p)) := by
  refine ⟨h.band.pd hs i, ?_⟩
  filter_upwards [hs.valid, h.lower] with _ hs h p hp x hx
  rw [((h p hp).eventuallyEq_of_mem (hs.isOpen_lower.mem_nhds hx)).pd_eq]
  simp [SmoothBranching.pd]

lemma JointDomain.pd (h : JointDomain B U D A f) (i : Fin 4) :
    JointDomain B U D A (fun p => SmoothBranching.pd i (f p)) := by
  intro p hp x hx
  have he := (h p hp x hx).fderiv.clm_apply_const (c := (0, Pi.single i 1)) (.const _)
  simp only [one_mul] at he
  refine he.congr ?_
  filter_upwards [(h p hp x hx 1).cd] with _ hd
  filter_upwards [hd.eventually (by simp)] with z hz
  exact DFunLike.congr_fun
    (((hz.differentiableAt (by simp)).hasFDerivAt.comp (f := fun x => (z.1, x)) z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv) _

lemma WValid.jet_zoom_pair (hs : WValid S) {x : Hy (V 4)} (hx : Ev (x ∈ S.band))
    {F : Hy (X × V 4 → E)} {a : Hy ℝ} (h : AllJetAt B a F (p, x)) :
    AllJetAt B a (fun z => F (z.1, S.zoom x z.2)) (p, 0) := by
  refine AllJetAt.comp_centered (by simpa using h) ?_
  simp only [Sector.zoom_zero]
  exact jet_sub_id.fst.prodMk (jet_const_family p (hs.jet_zoom hx jet_sub_id))

lemma JointDomain.band (h : JointDomain B U S.domain A f) (hs : WValid S) :
    JointBand B U S A 0 f := by
  intro p hp x hx
  simp only [Real.rpow_zero, mul_one]
  exact hs.jet_zoom_pair hx (h p hp x (hx.mono fun h => h.1))

namespace Capsule

variable {c : Capsule} {θ : Turf}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U' : Hy (Set Y)}

section
variable {r : Hy (X → ℤ → Page)}

lemma Tapes.mono_budget (h : c.Tapes B U A r) (hle : B ≤ B') :
    c.Tapes B' U A r :=
  { h with joint := fun p hp j y t => (h.joint p hp j y t).mono_budget hle }

lemma Tapes.freeze (h : c.Tapes B U A r) (hp : Ev (p ∈ U)) :
    c.Tapes B U' A (fun _ => r p) where
  box := by
    obtain ⟨R, hr, hb⟩ := h.box
    exact ⟨R, hr, (hb.and hp).mono fun h _ _ => h.1 p h.2⟩
  clears := (h.clears.and hp).mono fun h _ _ => h.1 p h.2
  joint q _ j y t := jet_const_family q (jet_slice (h.joint p hp j y t))

end

variable {g v : Hy (X → Packet θ)}

lemma Ready.mono_budget [Cusp.Engine] (h : c.Ready B U g) (hle : B ≤ B') :
    c.Ready B' U g :=
  { h with region := h.region.mono_budget hle, tapes := h.tapes.mono_budget hle }

lemma Variation.mono_budget [Cusp.Engine] (h : c.Variation B U A g v) (hle : B ≤ B') :
    c.Variation B' U A g v :=
  { h with
    slots := fun p hp t => (h.slots p hp t).mono_budget hle
    stem := h.stem.mono_budget hle
    tapes := h.tapes.mono_budget hle }

lemma Ready.freeze [Cusp.Engine] (h : c.Ready B U g)
    (hp : Ev (p ∈ U)) (hv : ParamRegion B U') :
    c.Ready B U' (fun _ => g p) where
  valid := h.valid
  sector := h.sector
  time := h.time
  rates := (h.rates.and hp).mono fun h _ _ => h.1 p h.2
  period := h.period
  region := hv
  well := (h.well.and hp).mono fun h _ _ => h.1 p h.2
  law := (h.law.and hp).mono fun h _ _ => h.1 p h.2
  frames := by
    obtain ⟨K, hk, hs, hm⟩ := h.frames
    exact ⟨K, hk, hs, (hm.and hp).mono fun h _ _ => h.1 p h.2⟩
  safe := by
    obtain ⟨K, hk, hs, hm⟩ := h.safe
    exact ⟨K, hk, hs, (hm.and hp).mono fun h _ _ => h.1 p h.2⟩
  central := (h.central.and hp).mono fun h _ _ => h.1 p h.2
  slots q _ t := jet_const_family q (jet_slice (h.slots p hp t))
  settings := .of_const (h.settings.slice hp)
  stem := .of_const (h.stem.slice hp)
  tapes := h.tapes.freeze hp

omit [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma Tracks.freeze [Cusp.Engine] (h : c.Tracks U g) (hp : Ev (p ∈ U)) :
    c.Tracks U' (fun _ => g p) := by
  obtain ⟨i, hr, hg, hq, he, hl, hd, ht⟩ := h
  exact ⟨i, hr, hg, hq, he, hl, hd, fun _ _ => ht p hp⟩

variable {d : Hy ℝ} {a : ℝ} {h h₀ R f : Hy (X → V 4 → Ten ℝ)}

lemma Torque.freeze (t : c.Torque θ B U A d a h h₀ R f)
    (hp : Ev (p ∈ U)) :
    c.Torque θ B U' A d a
      (fun _ => h p) (fun _ => h₀ p) (fun _ => R p) (fun _ => f p) where
  pos := t.pos
  tiny := t.tiny
  low := .of_const (t.low.slice hp)
  high := .of_const (t.high.slice hp)
  target := .of_const (t.target.slice hp)
  lower n := JointDomain.of_const ((t.lower n).slice hp)
  band n := JointBand.of_const ((t.band n).slice hp)

/-- Reduce to one parameter value while keeping the family formulation,
e.g. to attach a variation only available at that parameter value. -/
lemma Tack.freeze [Cusp.Engine] (t : c.Tack B U g d h h₀ f)
    (hp : Ev (p ∈ U)) (hv : ParamRegion B U') :
    c.Tack B U' (fun _ => g p) d (fun _ => h p) (fun _ => h₀ p) (fun _ => f p) where
  ready := t.ready.freeze hp hv
  tracks := t.tracks.freeze hp
  torque := t.torque.freeze hp

end Capsule

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge
