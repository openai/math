module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Path
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

open scoped Names

open_stabilization_methods

/-!
# Correction step in the exterior

We do not try to treat the oscillatory solution as a small perturbation
in high norms. Rather we correct a WKB approximation which is good up
to a moderate number of derivatives, with explicit losses at such
orders. We assume WKB structure through much lower order in order to use
the low-level inverse estimate of `PortalAPI`; for higher derivatives
there will be a separate argument based on linear prolongation and
high-frequency propagation.

This file is the correction interface. It includes:

* `edit`: choose a solution within a threshold; `flow`: linearized solver
* `Draft`: hypotheses on approximate solution
* `Copy`: conclusions after correction, including an accuracy statement
  for linearized solutions. As with `Accurate`, for this we use *finite
  differences right through the approximation*; in particular we don't
  require differentiability of a chosen WKB construction.
* `EditAPI`: the correction results, including regularity for paths

The last section also gives the whole-stage interface.
For related arguments see in particular Hn and Xo.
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

/-- Scaled jets. -/
def Sharp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Hy ℝ) (A : Set Sp) (n : ℕ) (B : Hy ℝ) (f : Hy (Ground E)) :=
  ∀ x : Hy Sp, Ev (x ∈ A) →
    JetAt Budget.base n B (fun y => f.uncurry (x + K⁻¹ • y)) 0

namespace Deck

variable (d : Deck)

abbrev Ready (j : ℕ) (s : Request) := slotsGauge.mem s.1 ∧ d.Ext j s.2

def Inside (n : ℕ) (K : ℝ) (a u : State) :=
  Iso (4*n) univ (u - a) (K ^ 200)⁻¹

def edit (n : ℕ) (K : ℝ) (p : Request) (a : State) :=
  Classical.epsilon fun u => Inside n K a u ∧ d.Exact (4*n) p u

def flow (p : Request) (u : State) : Request →ₗ[ℝ] State :=
  chooseLin fun s w => d.Ready W s ∧ d.Slope W p u s w

def shift (s : Request) : Request :=
  (fun z => s.1 (z + d.setup.reps d.P), fun t => s.2 (t + d.P))

/-- Base hypotheses; the trace `p.2` has qualitative high regularity,
whereas `a` is only moderately regular but very accurate. -/
structure Draft (ω : Scale) (b n : ℕ) (p : Hy Request) (a : Hy State) : Prop where
  forecast : d.Forecast (10*n) p.1 a
  high : Ev (d.Ext b p.2 ∧ Function.Periodic p.2 d.P)
  vanishes : Ev (d.Vanishes (a - p.2))
  sharp : Sharp ω.K d.active (9*n) 1 a.j1
  error : Sharp ω.K d.active (9*n) (ω.K ^ (100*n))⁻¹ (d.error p a)
  portal (u : Hy State) : Ev (Inside n ω.K a u) → d.Portal ω p.1 u

/-- Quality of an approximation increment, with arbitrarily small factor
`δ` and trace variation in direction `s`. -/
structure Addendum (ω : Scale) (n : ℕ) (p : Hy Request) (a : Hy State)
    (s : Hy Request) (δ : Hy ℝ) (v : Hy State) : Prop where
  patch : Ev (d.Patch (4*n) (δ • s.2) v)
  sharp : Sharp ω.K d.active (3*n) (δ * ω.K) v.j1
  error : Sharp ω.K d.active (3*n) (δ * (ω.K ^ (100*n))⁻¹)
    (d.error (p + δ • s) (a + v) - d.error p a)

abbrev keepLevel (b : ℕ) := b - 100 * W

/-- Corrected, with a small change through order n. The solver and its
flow are polynomial at high levels if the input is (and the trace
itself satisfies a low bound). -/
structure Copy (ω : Scale) (b n : ℕ) (p : Hy Request) (a u : Hy State) : Prop where
  solves : Ev (d.Exact (keepLevel b) p u)
  close : u - a ≲g[Iso n univ] (ω.K ^ n)⁻¹
  uniq : Ev (∀ w, Inside n ω.K a w → d.Exact (4*n) p w → w = u)
  stable : Ev (d.Stable p.1 u)
  solves_flow : Ev (∀ s, d.Ready b s → d.Slope (keepLevel b) p u s (d.flow p u s))
  shift_flow : Ev (∀ s, d.Ready b s →
    d.flow p u (d.shift s) = fun t => d.flow p u s (t + d.P))
  close_flow (s : Hy Request) : Ev (d.Ready b s) → s.1 ≲g[slotsGauge] 1 →
    ∃ tol : Hy ℝ, Ev (0 < tol) ∧
      ∀ (δ : Hy ℝ), Ev (δ ∈ Ioo 0 tol) → ∀ (v : Hy State), d.Addendum ω n p a s δ v →
        δ • d.flow p u s - v ≲g[Iso n univ] δ * (ω.K ^ n)⁻¹
  poly : p.2 ≲g[ω.poly, Iso b univ] 1 → JB d.active 1 1 p.2.uncurry →
    (u ≲g[ω.poly, Iso (keepLevel b) univ] 1) ∧
      (∀ s : Hy Request, Ev (d.Ready b s) → s ≲g[ω.poly, reqGauge b] 1 →
        d.flow p u s ≲g[ω.poly, Iso (keepLevel b) univ] 1)

end Deck

open Deck

class EditAPI : Prop where
  correct {d : Deck} {q b n : ℕ} {ω : Scale} {p : Hy Request} {a : Hy State}
    (firm : d.Firm q b) (large : 1000 * W ≤ n) (range' : 20*n ≤ q) (h : d.Draft ω b n p a) :
    d.Copy ω b n p a (d.edit n ω.K p a)
  path {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {d : Deck} {q b n : ℕ} {ω : Scale} {p : Hy (P → Request)}
    {dp : Hy (P → P → Request)} {a : Hy (P → State)} {D : Set P}
    (firm : d.Firm q b) (large : 1000 * W ≤ n) (range' : 20*n ≤ q) (hD : IsOpen D)
    (draft : ∀ x : Hy P, Ev (x ∈ D) → d.Draft ω b n (p x) (a x))
    (coherence : ∀ x y : Hy P, Ev (x ∈ D) → Ev (y ∈ D) → ‖y - x‖ ≺[ω.poly] 1 →
      a y - a x ≺₀g[ω.poly, Iso (4*n) univ] 1)
    (data : Ev (Jets (reqGauge b) D p dp))
    (dp_ready : Ev (∀ x ∈ D, ∀ v, d.Ready b (dp x v))) :
    Ev (let u := fun x => d.edit n ω.K (p x) (a x)
        Jets (Iso (keepLevel b) univ) D u (fun x v => d.flow (p x) (u x) (dp x v)))

/-! ## Combined stage interface

Now describe the entire continuation step in one exterior region,
as a contract on states, representatives, columns and variations.

* `Experiment`: dial/state request, WKB representative and leading
  column
* `Deck.Boarding`: input conditions, including WKB on the collar
* `Deck.Arrival`: properties of the continued solution; the
  linearization uses the same `flow` as in the correction step
* `StageAPI`: a continuation procedure with this specification,
  also working along paths

The WKB stamp (`label`) here uses the parameters generated by
**evaluating** the representative for the residuals, as these
residuals concern the approximation.
-/

/-- Input WKB order, for target order `n`. -/
def fuel (n : ℕ) := 10^9 * W * n

/-- Request, representative, leading column. -/
structure Experiment where
  request : Request
  rep : Rep
  col : Request

def Experiment.dial (e : Experiment) := e.request.1

/-- Region avoiding the active packet. -/
def Beam.clear (b : Beam) (q : ℕ) (K : ℝ) : Set Sp :=
  {x | 1 < b.ρ x ∨ Long q * Real.log K < b.age x}

namespace Deck

variable (d : Deck)

def Equipped (n b : ℕ) := 1000 * W ≤ n ∧ d.Firm (2 * fuel n) b

def shadow : Set Sp := {x | x ∈ d.field ∧ d.h x < 0}

def label (K : ℝ) (p : Request) (r : Rep) : Stamp :=
  stamp Reduced.qform K (d.env p.1 (curry (r.eval K))).uncurry p.2.uncurry r

structure Column (j : ℕ) (c : Hy Request) : Prop where
  knobs : c.1 ≲g[slotsGauge] 1
  bound : JB d.active j 1 c.2.uncurry
  equation : Ev (EqOn (d.dF d.ξ d.u c.2 c.1).uncurry 0 d.active)

/-- Hypotheses at one parameter. The state prescribes the trace:
requested solution must agree with it through the shadow (and recover
the tapered equation on the collar). -/
structure Boarding (ω : Scale) (n b : ℕ) (e : Hy Experiment) : Prop where
  column : d.Column (fuel n) e.col
  valid : Ev (d.setup.Valid d.P e.dial)
  high : Ev (d.Ready b e.request)
  dial : Ev (e.dial = d.ξ + ω.σ • e.col.1)
  echo : Ev (Function.Periodic e.request.2 d.P ∧
    Rep.Periodic d.collar d.P e.rep ∧ Shifts d.active (tx d.P 0) e.col.2.uncurry)
  cert : Accurate ω d.beam d.collar (fuel n) 1 e.col.2.uncurry
    (d.label ω.K e.request e.rep - d.blank)
  bounded : JB d.active 1 1 e.request.2.uncurry
  poly : e.request ≲g[ω.poly, reqGauge b] 1
  dim (x : Hy Sp) : Ev (x ∈ d.shadow) →
    jnorm 1 (e.request.2 - d.u).uncurry x ≺[ω.sub] 1

/-- WKB certificate for a variation of dial/state, with leading column
`c`. We can encode the variation with arbitrarily small steps, as an
increment of representatives. -/
def Twin (ω : Scale) (A : Set Sp) (j : ℕ) (p : Hy Request) (r : Hy Rep)
    (s c : Hy Request) :=
  ∀ tol : Hy ℝ, Ev (0 < tol) →
    ∃ (δ : Hy ℝ) (q : Hy Rep), Ev (δ ∈ Ioo 0 tol) ∧
      Accurate ω d.beam A j δ c.2.uncurry
        (d.label ω.K (p + δ • s) q - d.label ω.K p r)

def Rested (A : Set Sp) (r : Rep) :=
  EqOn r.g d.u.uncurry A ∧ EqOn r.amp 0 (padded A) ∧ EqOn r.φ d.beam.φ A

/-- Rest at a specified parameter, for exactness there. -/
def Grounded (e : Experiment) :=
  EqOn e.col.2.uncurry 0 d.active ∧ e.col.1 = 0 ∧ d.Rested d.collar e.rep ∧
    EqOn e.request.2.uncurry d.u.uncurry (d.shadow ∪ d.collar)

/-- Very close experiments (extra orders here for normalization
and propagation). -/
structure Paired (ω : Scale) (n : ℕ) (e f : Hy Experiment) : Prop where
  column : Negl ω d.active (fuel n) (f.col.2 - e.col.2).uncurry
  rep : RepNegl ω d.collar (fuel n) (f.rep - e.rep)
  data : f.request - e.request ≺₀g[ω.poly, reqGauge (fuel n)] 1

/-- The continued solution. In shrinking coordinates (with bounded
rays), for another continuation we produce full WKB certificates.
In both cases we record leading behavior on and off the packet. -/
structure Arrival (ω : Scale) (n b : ℕ) (e : Hy Experiment) (u : Hy State)
    (r : Hy Rep) : Prop where
  exact : Ev (d.Exact (keepLevel b) e.request u)
  stable : Ev (d.Stable e.dial u)
  close : d.Close e.dial u
  portal : d.Portal ω e.dial u
  poly : u ≲g[ω.poly, Iso (keepLevel b) univ] 1
  glint : GlintAt ω d.active (d.beam.clear (2 * fuel n) ω.K) n
    ((u - d.u).uncurry - ω.σ • e.col.2.uncurry)
  haze : HazeAt ω d.active n (u - d.u).uncurry
  cert : d.rate ≤ 0 → Accurate ω d.beam d.active n 1 e.col.2.uncurry
    (d.label ω.K (e.dial, u) r - d.blank)
  echo : Ev (Rep.Periodic d.active d.P r)
  grounded : Ev (d.Grounded e) → Ev (u = d.u ∧ (d.rate ≤ 0 → d.Rested d.active r))
  slope : Ev (∀ s, d.Ready b s →
    d.Slope (keepLevel b) e.request u s (d.flow e.request u s))
  shift : Ev (∀ s, d.Ready b s →
    d.flow e.request u (d.shift s) = fun t => d.flow e.request u s (t + d.P))
  slope_poly (s : Hy Request) : Ev (d.Ready b s) → s ≲g[ω.poly, reqGauge b] 1 →
    d.flow e.request u s ≲g[ω.poly, Iso (keepLevel b) univ] 1
  glint_flow (s c : Hy Request) : Ev (d.Ready b s) → d.Column (fuel n) c →
    Ev (s.1 = ω.σ • c.1) → d.Twin ω d.collar (fuel n) e.request e.rep s c →
      GlintAt ω d.active (d.beam.clear (2 * fuel n) ω.K) n
        ((d.flow e.request u s).uncurry - ω.σ • c.2.uncurry)
  twin (hwest : d.rate ≤ 0) (s c : Hy Request) : Ev (d.Ready b s) →
    d.Column (fuel n) c → Ev (s.1 = ω.σ • c.1) →
    d.Twin ω d.collar (fuel n) e.request e.rep s c →
      d.Twin ω d.active n (e.dial, u) r (s.1, d.flow e.request u s) c

end Deck

class Procedure where
  voyage (d : Deck) (ω : Scale) (n : ℕ) : Hy (Experiment → State)
  logbook (d : Deck) (ω : Scale) (n : ℕ) : Hy (Experiment → Rep)

export Procedure (voyage logbook)

/-- Single-stage continuation. -/
class StageAPI [Procedure] : Prop where
  arrive {d : Deck} {ω : Scale} {n b : ℕ} {e : Hy Experiment}
    (equipped : d.Equipped n b) (ok : d.Boarding ω n b e) :
    d.Arrival ω n b e (voyage d ω n e) (logbook d ω n e)
  coherence {d : Deck} {ω : Scale} {n b : ℕ} {e f : Hy Experiment}
    (equipped : d.Equipped n b) (ok : d.Boarding ω n b e) (ok' : d.Boarding ω n b f)
    (paired : d.Paired ω n e f) :
    RepNegl ω d.active n (logbook d ω n f - logbook d ω n e)
  jets {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {d : Deck} {ω : Scale} {n b : ℕ} {E : Hy (P → Experiment)}
    {s : Hy (P → P → Request)} {D : Set P}
    (equipped : d.Equipped n b) (hD : IsOpen D)
    (ok : ∀ x : Hy P, Ev (x ∈ D) → d.Boarding ω n b (E x))
    (pairs : ∀ x y : Hy P, Ev (x ∈ D) → Ev (y ∈ D) → ‖y - x‖ ≺[ω.poly] 1 →
      d.Paired ω n (E x) (E y))
    (data : Ev (Jets (reqGauge b) D (fun x => (E x).request) s))
    (ready : Ev (∀ x ∈ D, ∀ v, d.Ready b (s x v))) :
    Ev (let u := voyage d ω n ∘ E
        Jets (Iso (keepLevel b) univ) D u
          (fun x v => d.flow (E x).request (u x) (s x v)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
