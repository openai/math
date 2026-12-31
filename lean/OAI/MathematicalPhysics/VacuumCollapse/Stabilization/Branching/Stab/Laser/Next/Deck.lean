module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Lane
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Clip
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Thermal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

open scoped Names

open_stabilization_methods

/-!
# Two instances of exterior continuation

Both before and after global nonlinear correction in the shrinking
chamber, we have to extend the construction of laser solutions across an
exterior region. Before correction: extend in shrinking coordinates from
the region around the horizon to the outer rim (through the switch).
After correction: extend in expanding coordinates, starting in the switch
region. The nonlinear continuation method is the same; the required WKB
data is different (bounded ray lifetime through the shrinking annulus vs.
unbounded tails through the full expanding chamber).

Here are the common setup (`Deck`), conditions on the reference
(`Firm`), low-level WKB hypotheses on a varying state (`Portal`),
and the interface for a key linear estimate (`PortalAPI`). For later
continuation arguments we also define the nonlinear data (`Request`
and the equations `Exact` and `Slope`).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

abbrev State := Ground (Ten ℝ)
abbrev Dial := Slots ℝ

/-- Default buffer, in particular for qualitative losses in
applications of wave theory. -/
def W : ℕ := 1000000000

/-- Background geometry, equation, feedback and reference values. -/
structure Deck where
  R : ℝ
  h : Scalar
  depth : ℝ
  P : ℝ
  beam : Beam
  setup : Setup
  rate : ℝ
  γ : ℕ
  ξ : Dial
  u : State
  deriving Inhabited

/-- Continuation data: allocation dial, and high-order trace given
in terms of a global state. -/
abbrev Request := Dial × State

abbrev reqGauge (j : ℕ) : Gauge Request :=
  slotsGauge.prod (Iso j univ)

namespace Deck

variable (d : Deck)

/-! ## Geometry and cutoffs

Use a height function `h` with spacelike levels in the transition
region. Waves to be solved for will vanish at negative heights.
-/

def center : Set (V 3) := {x | rad x < d.R}

/-- Region to impose equations. -/
def field : Set Sp := sp ⁻¹' d.center

/-- Active layer. -/
def active : Set Sp := {x | x ∈ d.field ∧ -d.depth < d.h x}

/-- Inner collar within the layer. -/
def collar : Set Sp := {x | x ∈ d.active ∧ d.h x < 2}

def plusCollar : Set Sp := {x | x ∈ d.active ∧ d.h x < 3}

/-- A slightly larger collar. -/
def apron : Set Sp := {x | x ∈ d.field ∧ d.h x ∈ Ioo (-d.depth - 1) 3}

/-- Closed region permitting support in the chamber. -/
def shell : Set Sp := {x | rad (sp x) ≤ d.R ∧ 0 ≤ d.h x}

/-- One on `h < 0`, zero on the high side of the collar. -/
def taper : Ground ℝ := fun t x => Real.smoothTransition (1 - d.h (tx t x))

/- The projection of an exterior state always uses the ball. -/

def vault : Shop where
  out := ball d.R
  inner := fun t => {x | d.h (tx t x) < 0}
  st := ballStencil

/-- For solving wave equations with zero data below the rim, we use
a shop on the ball in shrinking coordinates (open exit through the
outer boundary), on the torus in expanding coordinates (no exit).
In both cases nontrivial equations and estimates occur only within the
ball, up to lattice copies; in the latter case all departures must be
zero even in a neighborhood of the ball boundary.
See `Vault` for this support and projection bookkeeping. -/
def shop : Shop :=
  { d.vault with out := if d.rate ≤ 0 then ball d.R else univ }

/-- Slice-L² in the central ball, uniformly in time. -/
def sl {E : Type} [NormedAddCommGroup E] : Gauge (Ground E) :=
  .pi fun _ => .L2 (MeasureTheory.volume.restrict d.center)

/-! ## Equations

Use the clipped doctrine, so the equations are hyperbolic even at bad
states outside the layer. Use stamps (WKB data for *actual* equations)
only within the layer.
-/

def scene (ξ : Dial) : Scene := ⟨d.setup, Paint.basic d.rate, ξ⟩

abbrev F (ξ : Dial) (u : State) := (clip d.γ).eval (d.scene ξ) u
abbrev dF (ξ : Dial) (u v : State) (η : Dial) := (clip d.γ).devalξ (d.scene ξ) u v η
abbrev env (ξ : Dial) (u : State) := (clip d.γ).env (d.scene ξ) u
abbrev lc (ξ : Dial) (u : State) := (clip d.γ).lc (d.scene ξ) u

/-- WKB representative and errors relative to the local equations
with parameters coming from the given state (not necessarily the
evaluation of the representative). -/
def mark (K : ℝ) (ξ : Dial) (u : State) (r : Rep) : Stamp :=
  stamp Reduced.qform K (d.env ξ u).uncurry u.uncurry r

abbrev blank : Stamp := rested d.beam d.u.uncurry

/-- Continuation equation. Away from the collar, `F` must vanish. -/
def error (p : Request) (u : State) : State :=
  d.F p.1 u - d.taper • d.F p.1 p.2

def linearized (p : Request) (u : State) (s : Request) (w : State) : State :=
  d.dF p.1 u w s.1 - d.taper • d.dF p.1 p.2 s.2 s.1

/-- Our regularity also imposes spatial periodicity. -/
structure Ext (j : ℕ) (u : State) : Prop where
  iso : (Iso j univ).mem u
  per : u.Per univ
  canon : ∀ t, d.vault.Canon (u t)

def Vanishes (w : State) := ∀ t, d.shop.Safe t (w t)

structure Patch (j : ℕ) (f u : State) : Prop where
  ext : d.Ext j u
  vanishes : d.Vanishes (u - f)

structure Exact (j : ℕ) (p : Request) (u : State) : Prop where
  patch : d.Patch j p.2 u
  per : Function.Periodic u d.P
  equation : EqOn (d.error p u).uncurry 0 d.field

structure Slope (j : ℕ) (p : Request) (u : State) (s : Request) (w : State) : Prop where
  patch : d.Patch j s.2 w
  equation : EqOn (d.linearized p u s w).uncurry 0 d.field

/-! ## Requirements -/

/-- Stability test (triviality of the homogeneous bounded past problem). -/
def Stable (ξ : Dial) (u : State) :=
  ∀ w : State, (Wave 32 (Iic 0)).mem w → w.Class 2 (Iic 0) → d.shop.FitsOn (Iic 0) w →
    (∀ t ≤ 0, ∀ x ∈ d.center, d.dF ξ u w 0 t x = 0) →
      ∀ t ≤ 0, w t = 0

def Lifetime :=
  d.rate ≤ 0 ∧
  ∃ B : ℝ, ∀ x y : Sp, (Lor.ofSlice (met d.u)).Causal d.shell x y → y 0 - x 0 ≤ B

/-- Reference thermal bound sufficient through level `b`. -/
def Rated (b : ℕ) :=
  ∃ (K : Set (V 3)) (ν v : ℝ), d.shell ⊆ sp ⁻¹' K ∧ sp ⁻¹' K ⊆ closure d.active ∧
    Gear.Zephyr d.P ν (met d.u) K ∧ Gear.Rated d.P K (met d.u) (d.lc d.ξ d.u) v ∧
    v ≤ -1 ∧ 0 < ν ∧ v + ν * (b + W : ℝ) < 0

abbrev baseA : Sp → Mat 4 4 := Reduced.psym ∘ d.u.uncurry

def Outflow (g : Sp → Mat 4 4) :=
  (d.rate ≤ 0 → ∀ x : Sp, rad (sp x) = d.R → (Cone.ofSlice (g x)).temporal (grad (rad ∘ sp) x)) ∧
  (∀ x ∈ d.field, |d.h x| ≤ 1 → (Cone.ofSlice (g x)).temporal (grad d.h x))

/-- Two levels: a moderate WKB reserve `q`, and a (usually much
higher) regularity reserve `b` for the actual solutions. -/
structure Firm (q b : ℕ) : Prop where
  large : 100 * W ≤ q
  levels : q ≤ b
  period : 1 ≤ d.P
  radius : d.R ∈ Icc 0.05 0.25
  deep : 2 ≤ d.depth
  height : Profile ⊤ (curry d.h)
  echo : Function.Periodic d.h (tx d.P 0)
  contained : 0 < d.rate → ∀ x, -d.depth ≤ d.h x → sp x ∈ ball (d.R - 0.01)
  inside : d.rate ≤ 0 → ∀ x, d.h x ≤ 4 → sp x ∈ ball d.R
  normal : ∀ x ∈ d.field, |d.h x| ≤ 1 → sp (grad d.h x) ≠ 0
  stencil : ∃ st, d.shop.Accepts st
  smooth : d.setup.Smooth b
  periodic : d.setup.Periodic d.P
  timed : ∃ pad > 0, d.setup.Timed pad
  valid : d.setup.Valid d.P d.ξ
  locus : d.setup.locus ⊆ {x | x ∈ d.field ∧ 2 ≤ d.h x}
  ext : d.Ext q d.u
  base_per : Function.Periodic d.u d.P
  safe : ∀ x ∈ closure d.active, Safe d.γ (d.u.uncurry x)
  equation : EqOn (d.F d.ξ d.u).uncurry 0 d.active
  outflow : d.Outflow (met d.u)
  stable : d.Stable d.ξ d.u
  climate : d.Lifetime ∨ d.Rated b
  road : d.beam.Road d.active d.plusCollar d.baseA d.P q (Tiny q)
  west_valid : d.rate ≤ 0 → d.beam.Valid d.active d.baseA d.P q

/-! ## Varying profiles -/

structure Close (ξ : Hy Dial) (u : Hy State) : Prop where
  dial : ξ - d.ξ ≺₀g[slotsGauge] 1
  state : u - d.u ≺₀g[Iso 1 univ] 1

structure Forecast (j : ℕ) (ξ : Hy Dial) (u : Hy State) : Prop where
  close : d.Close ξ u
  valid : Ev (d.setup.Valid d.P ξ)
  ext : Ev (d.Ext j u)
  per : Ev (Function.Periodic u d.P)

abbrev fog (ω : Scale) : Hy ℝ := ω.K ^ (-1/8 : ℝ)
abbrev dew (ω : Scale) : Hy ℝ := (ω.K ^ 8)⁻¹

/-- WKB control for the low estimate. On active sites we need
evaluation and slow mode control; phase and single-profile
equation estimates are needed only on the lanes up through the
logarithmic age cutoff (with room). -/
structure PortalRep (ω : Scale) (ξ : Hy Dial) (u : Hy State) (r : Hy Rep)
    (q : ℕ) : Prop where
  large : W ≤ q
  road : d.beam.Road d.active d.plusCollar d.baseA d.P q (Tiny q)
  support : Ev (∀ x ∈ d.active,
    1 < d.beam.ρ x ∨ Long q * Real.log ω.K < d.beam.age x → ∀ t, r.amp (x,t) = 0)
  slow : JB d.active 6 (fog ω) (r.g - d.u.uncurry)
  eval : JB d.active 2 (dew ω) (u.uncurry - r.eval ω.K)
  lane (x : Hy Sp) (h : Ev (x ∈ d.active ∧ d.beam.ρ x < 5 ∧
      d.beam.age x < 2 * Long q * Real.log ω.K)) :
    JetAt .base 7 (fog ω) (r.φ - d.beam.φ) x ∧
    JetAt .base 1 (dew ω) (d.mark ω.K ξ u r).2.1.2 x ∧
    ∀ t : Hy ℝ,
      JetAt .base 3 (fog ω) r.amp (x,t) ∧
      JetAt .base 1 (dew ω) (d.mark ω.K ξ u r).2.1.1 (x,t)

def Portal (ω : Scale) (ξ : Hy Dial) (u : Hy State) :=
  ∃ (r : Hy Rep) (q : ℕ), d.PortalRep ω ξ u r q

structure Low (ω : Scale) (ξ : Hy Dial) (u : Hy State) : Prop where
  stable : Ev (d.Stable ξ u)
  estimate : ∀ (w : Hy State) (ε : Hy ℝ), Ev (d.Ext W w) → Ev (d.Vanishes w) →
    d.dF ξ u w 0 ≲g[d.sl] ε → w.j1 ≲g[d.sl] ω.K ^ 10 * ε

end Deck

/-- Low-level inverse estimate and stability in spite of the large
potential in the linearization. Compare V.N4. This interface is used
for correction, and for stability at the final solution. -/
class PortalAPI : Prop where
  low {d : Deck} {q b : ℕ} {ω : Scale} {ξ : Hy Dial} {u : Hy State}
    (firm : d.Firm q b) (h : d.Forecast W ξ u) (portal : d.Portal ω ξ u) :
    d.Low ω ξ u

/-! ## Further linear tools

* `BulwarkAPI.rescue`: solve for a supported correction for the
  **reference** linearized wave with feedback. Here there is no large
  parameter. This is used for WKB profile equations.
* `BulwarkAPI.defend`: top-energy tool for nonlinear correction.
  For a reference (possibly prolonged) linear wave system, assume
  favorable transport. For a C¹/C⁰-close system and an all-time
  supported field with qualitative bounds, estimate slice L² of its
  derivative by that of its source and itself.
-/

def Global {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) (f : Ground E) :=
  f.Per univ ∧ (Iso j univ).mem f

namespace Deck

variable (d : Deck)

/-- Linear solver predicate, around the reference. -/
def Rescues (j : ℕ) (f w : State) :=
  d.Ext j w ∧ d.Vanishes w ∧ EqOn (d.dF d.ξ d.u w 0).uncurry f.uncurry d.field

def rescue : State →ₗ[ℝ] State := chooseLin (d.Rescues W)

structure Reserve (j : ℕ) : Prop where
  solves (f : State) : Global j f → d.Vanishes f → d.Rescues (j - W) f (d.rescue f)
  periodic (f : State) : Global j f → d.Vanishes f → Function.Periodic f d.P →
    Function.Periodic (d.rescue f) d.P
  bound : ∃ C > 0, ∀ f : State, f.Per univ → d.Vanishes f →
    ∀ B, Iso j univ f B → Iso (j - W) univ (d.rescue f) (C * B)

variable {I : Type} [Fintype I] [DecidableEq I]

def principal (l : Ground (LC I ℝ)) : Ground (Mat 4 4) := fun t x => (l t x).a

/-- Lower thermal requirement here than in `Rated`, as we use this
for one low energy estimate *after* prolongation. -/
structure Tower (l : Ground (LC I ℝ)) : Prop where
  principal : principal l = principal (d.lc d.ξ d.u)
  good : ∀ t x, (l t x).good
  reg : Global W l
  per : Function.Periodic l d.P
  climate : d.Lifetime ∨
    ∃ (K : Set (V 3)) (ν v : ℝ), d.shell ⊆ sp ⁻¹' K ∧ sp ⁻¹' K ⊆ closure d.active ∧
      Gear.Zephyr d.P ν (met d.u) K ∧ Gear.Rated d.P K (met d.u) l v ∧
      0 < ν ∧ v + ν < 0

def hit (l : Ground (LC I ℝ)) (v : Ground (I → ℝ)) : Ground (I → ℝ) :=
  fun t x => (l t x).resid (v.j2 t x)

end Deck

class BulwarkAPI : Prop where
  rescue {d : Deck} {q b j : ℕ}
    (firm : d.Firm q b) (min : 2 * W ≤ j) (room : j + W ≤ q) : d.Reserve j
  defend {d : Deck} {q b : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {l₀ : Ground (LC I ℝ)} {l : Hy (Ground (LC I ℝ))} {v : Hy (Ground (I → ℝ))}
    {ε : Hy ℝ}
    (firm : d.Firm q b) (tower : d.Tower l₀)
    (good : Ev (∀ t x, (l t x).good))
    (reg : Ev (Global W l))
    (aclose : Deck.principal l - Deck.principal l₀ ≺₀g[Iso 1 univ] 1)
    (close : l - l₀ ≺₀g[Iso 0 univ] 1)
    (high : Ev (Global W v))
    (traces : Ev (∀ t, d.shop.Safe t (v t)))
    (low : v ≲g[d.sl] ε)
    (source : Deck.hit l v ≲g[d.sl] ε) :
    v.j1 ≲g[d.sl] ε

/-!
## Leading behavior from exterior continuation

Common across shrinking and expanding continuation. In particular
we want to ignore fast oscillations in a clear region of the expanding
chamber relevant to its horizon.
-/

/-- Leading discrepancy, also for variations. The field differs from
the prescribed slow modulation by little-o of the modulation size.
On a chosen set, the discrepancy also has a slow extension. -/
structure GlintAt (ω : Scale) (zone : Set Sp) (clear : Hy (Set Sp))
    (n : ℕ) (f : Hy TenField) : Prop where
  low : Next.Little zone 0 ω.σ f
  trace : ∃ g : Hy TenField, Next.Little zone n ω.σ g ∧ Ev (EqOn g f (zone ∩ clear))

/-- Oscillatory regime in the exterior. The nominal solution is
close in first derivative; its increment splits into slow and fast
parts. We have estimates with power savings. -/
structure HazeAt (ω : Scale) (zone : Set Sp) (n : ℕ) (f : Hy TenField) : Prop where
  one (x : Hy Sp) (hx : Ev (x ∈ zone)) :
    Ev (ContDiffAt ℝ 1 f x) ∧ jnorm 1 f x ≺[ω.sub] 1
  split : ∃ g : Hy TenField, ∀ x : Hy Sp, Ev (x ∈ zone) →
    Ev (ContDiffAt ℝ n f x ∧ ContDiffAt ℝ n g x) ∧
    jnorm n g x ≺[ω.sub] 1 ∧
    jnorm n (fun y => (f - g) (x + ω.K⁻¹ • y)) 0 ≺[ω.sub] ω.K⁻¹

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
