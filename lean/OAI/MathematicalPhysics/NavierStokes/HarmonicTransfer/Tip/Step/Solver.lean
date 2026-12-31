module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Rigging
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scene

/-!
# Solving a tip step

## Endpoint solver

Paper II A5. Step query and answer for the stitching problem. The fields
in between the endpoints and their PDE are furnished separately, with the
same solver.

Step time runs from 0 to 1; `d` is the actual signed duration. The imposed
pose is `trek.p`. We represent the actual spatial fields on labels using
the chart

  x ↦ trek.p t (x + y t x).

We supply the frame displacement at entry and solve for the displacement
at exit. Likewise, entry and exit data are specified in the label space.
Symmetry makes storage simple: e.g., at a seam the auxiliary field W
is the angular generator times the scalar tag g (see `Data.raw`).

More variables have to be evolved within a step. The representation
may be reset at seams, keeping exact gluing of the physical fields.
Below, `SolverOK` controls the endpoint query, with guarantees on each
applicable route as well as whole families at once. For tuning, `same`
asserts endpoint compatibility under trek change by tester equivalence.
`EngineOK` provides physical fields including matching at the endpoints
and evolution identities.

The rates `r R` at which we ask for estimates are not inputs to the solver:
we get all applicable rates at once.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Set

variable [Scale]

structure Route where
  shape : Shape
  trek : PrescribedStep
  d : 𝓡
  stress : 𝓡
  data : Data
  y : AsymptoticVector3 → AsymptoticVector3

namespace Route

/-- Near-internal inputs; only two numbers are needed from the geometry. -/
structure Bulk {J : Type} {J₀ : ℕ → Type} [Model J J₀] (S : Set J) (c : J → Route) : Prop where
  radius : NearlyInternalOn (fun j => (c j).shape.radius) S
  m : NearlyInternalOn (fun j => (c j).shape.m) S
  trek : PrescribedStep.NITracks S (fun j => (c j).trek)
  d : NearlyInternalOn (fun j => (c j).d) S
  stress : NearlyInternalOn (fun j => (c j).stress) S
  data : NearlyInternalOn (fun x => (c x.1).data x.2) (S ×ˢ univ)
  y : NearlyInternalOn (fun x => (c x.1).y x.2) (S ×ˢ univ)

structure Plot (c : 𝓡 → Route) : Prop where
  shape : ∀ z, ‖z‖ < 1 → (c z).shape = (c 0).shape
  trek : PrescribedStep.Variation (fun z => (c z).trek)
  d : Disc (fun z => (c z).d)
  stress : Disc (fun z => (c z).stress)
  data : Data.Plot (fun z => (c z).data)
  y : ∀ x, Disc (fun z => (c z).y x)

variable [Params]

structure Valid (r R : ℝ) (c : Route) : Prop where
  good : c.shape.Good
  rates : Rates r R
  suits : PrescribedStep.Suits r c.trek
  d : ‖c.d‖ = 1
  stress : ‖c.stress‖ ≤ de (-100000)
  splits : c.data.Splits c.shape
  tame : c.shape.Tame R (de (-1.66)) c.y
  equiv : ∀ (g : O2) x, c.y (g.act x) = g.act (c.y x)

end Route

class Solver where
  endData : Route → Data
  endY : Route → AsymptoticVector3 → AsymptoticVector3

export Solver (endData endY)

class SolverOK [Params] [Solver] : Prop where
  inc {r R : ℝ} {c : Route} : c.Valid r R →
    ((ds (-0.01))⁻¹ • (endData c - c.data) : Data).Err c.shape
  incY {r R : ℝ} {c : Route} : c.Valid r R →
    c.shape.Tame R (de (-1.77)) (endY c - c.y)
  tame {r R : ℝ} {c : Route} : c.Valid r R → c.shape.Tame R (de (-1.66)) (endY c)
  equiv {r R : ℝ} {c : Route} : c.Valid r R →
    ∀ (g : O2) x, endY c (g.act x) = g.act (endY c x)
  same {r R : ℝ} {c b : Route} : c.Valid r R → b.Valid r R →
    { c with trek := b.trek } = b → PrescribedStep.SameAt r 1 c.trek.p b.trek.p →
    endData c = endData b ∧ endY c = endY b
  idle {r R : ℝ} {c : Route} : c.Valid r R →
    c.shape.m = 1 → PrescribedStep.Idle r c.trek → PrescribedStep.LowExit c.y (endY c)
  ni {r R : ℝ} {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J} {c : J → Route} :
    (∀ j ∈ S, (c j).Valid r R) → Route.Bulk S c →
    NearlyInternalOn (fun x => endData (c x.1) x.2) (S ×ˢ univ) ∧
    NearlyInternalOn (fun x => endY (c x.1) x.2) (S ×ˢ univ)
  plot {r R : ℝ} {c : 𝓡 → Route} :
    (∀ z, ‖z‖ < 1 → (c z).Valid r R) → Route.Plot c →
    Data.Plot (endData ∘ c) ∧ ∀ x, Disc (fun z => endY (c z) x)

/-!
## Physical solution on a tip step

Outputs supplementing the endpoint solver. Queries are as for the solver;
`raw` gives the physical fields throughout the step and `ink` some auxiliary
labels. Stress is included nonlinearly. On a large domain of trial data,
the endpoint identities always hold and the labels always solve transport.
With the marker identities in place we get the complete raw stressed
system (`HyperfiniteJoining.Scene`).

Recall this is in normalized step time. The velocity in this clock is

  v = imposed + d • BS ω,

where `imposed` includes time scaling (the motion's normalized-time wave).
-/

open Metric

class Engine where
  raw : Route → 𝓡 → Raw
  ink : Route → 𝓡 → AsymptoticVector3 → Tag

namespace Engine

/-- Sufficient padding to match across either endpoint. -/
def dates : Set 𝓡 := {t | ‖t‖ ≤ 1}

theorem dates_region {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    DiscRegion 𝓡 dates (closedBall 0 r) where
  nhds := closedBall_mem_nhds _ hr
  add_smul {_ _} hx hv {_} ht :=
    um_add hx ((um_smul_left ht.le (mem_closedBall_zero_iff.mp hv)).trans hr')

theorem dates_open : IsOpen dates := (dates_region one_pos le_rfl).isOpen

theorem dates_zero : 0 ∈ dates := by simp [dates]
theorem dates_one : 1 ∈ dates := by simp [dates]

theorem dates_time : Sig.TimeSet dates where
  zero := dates_zero
  norm _ ht := ht
  conn := ⟨fun x hx _ hy _ hz =>
    um_transfer hx (norm_mono (sub_nonneg.mpr hz.1) (sub_le_sub_right hz.2 x)) (um_sub hy hx)⟩

theorem dates_Icc : Icc 0 1 ⊆ dates :=
  dates_time.conn.out dates_zero dates_one

def imposed (c : Route) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  VJet.ceval (c.trek.cmd t) x

variable [Engine]

abbrev vel (c : Route) (t : 𝓡) := (raw c t).vel (imposed c t) c.d

def labels (c : Route) (t : 𝓡) : HyperfiniteJoining.Tag :=
  fun x => ((ink c t x).A, (ink c t x).X)

def Marked (c : Route) : Prop :=
  ∀ t ∈ dates, ∀ x, (ink c t x).Marker

/-- The storage identity, used at either end of the step. -/
def Match (c : Route) (t : 𝓡) (d : Data) : Prop :=
  raw c t = d.raw ∧ ink c t = d.tag

variable [Solver] [Params]

abbrev cost := de 5000

abbrev width := te (-20)

structure Report (c : Route) : Prop where
  start : Match c 0 (c.data.reset (Function.invFun (chart (c.trek.p 0) c.y)))
  stop : Match c 1 ((endData c).reset (Function.invFun (chart (c.trek.p 1) (endY c))))
  ink_reg : RegularOn (Function.uncurry (ink c)) (dates ×ˢ univ)
  ink_confined : ∀ t ∈ dates, Function.support (ink c t) ⊆ closedBall 0 1
  transported : ∀ t ∈ dates, ∀ x,
    dirDerivWithin univ (1, vel c t x) (Function.uncurry (ink c)) (t, x) = 0
  raw_reg : RegularOn (Function.uncurry (raw c)) (dates ×ˢ univ)
  vel_reg : RegularOn (Function.uncurry (vel c)) (dates ×ˢ univ)
  velocity : ∀ t ∈ dates, PhysicalVelocity (raw c t).ω
  ribbon : HyperfiniteJoining.Ribbon dates (vel c) cost (labels c)
  scene : Marked c →
    HyperfiniteJoining.Scene dates (imposed c) (fun _ => c.d) (fun _ => c.stress) cost width (raw c)

end Engine

open Engine

class EngineOK [Solver] [Engine] [Params] : Prop where
  report {r R : ℝ} {c : Route} : c.Valid r R → Report c
  ni {r R : ℝ} {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J} {c : J → Route} :
    (∀ j ∈ S, (c j).Valid r R) → Route.Bulk S c →
    NearlyInternalOn (fun p => raw (c p.1) p.2.1 p.2.2) (S ×ˢ dates ×ˢ univ) ∧
    NearlyInternalOn (fun p => ink (c p.1) p.2.1 p.2.2) (S ×ˢ dates ×ˢ univ)
  exterior {r R : ℝ} {c : 𝓡 → Route} :
    (∀ z, ‖z‖ < 1 → (c z).Valid r R) → Route.Plot c →
    ∀ t ∈ dates, ∀ x, 1 < ‖x‖ → Disc (fun z => (raw (c z) t).b x)
  disc {r R : ℝ} {c : 𝓡 → Route} :
    (∀ z, ‖z‖ < 1 → (c z).Valid r R) → Route.Plot c →
    ∀ a : 𝓡, ‖a‖ < cost⁻¹ → ∀ t ∈ dates, ∀ x, Disc (fun z => raw (c (a * z)) t x)

end HarmonicTransfer.Tip.Step

end

end OAI.MathematicalPhysics.NavierStokes
