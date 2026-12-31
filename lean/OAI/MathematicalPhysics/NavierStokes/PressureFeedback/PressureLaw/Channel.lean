module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.LocalPressureToolbox
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpatialAndObservationOperators
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ClearedAndSmoothPressureDayData


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-! ## The intermediate language -/

/-- The circuit data, with wire, delivery and signal index types. -/
structure Channel (ι κ σ : Type) where
  -- A wire is one spatial gate. At a decision time we can have
  -- several stages of transmissions. Among equal times,
  -- dependencies must strictly increase stage. Stage numerical
  -- values matter for spacing when compiling into pulses.
  -- Lower/upper = horizontal/spatial regularity count on
  -- send/return sides respectively (not necessarily ordered).
  -- Degree = gate's commutator degree (smoothing potential).
  time : ι → 𝓡
  stage : ι → 𝓡
  src : ι → Station
  dst : ι → Station
  lower : ι → ℕ
  upper : ι → ℕ
  degree : ι → ℕ
  axis : ι → AsymptoticVector3
  pre : ι → AsymptoticVector3 → Duo
  post : ι → AsymptoticVector3 → Duo

  -- Sources: sensor, other wires, external.
  sense : ι → FieldOn Duo
  mix : ι → ι → AsymptoticVector3 → 𝓡
  pin : ι → σ → AsymptoticVector3 → 𝓡

  -- Deliveries.
  taps : κ → ι
  act : κ → FieldOn Duo

variable [Params] {ι κ σ : Type} [Index ι] [Index κ] [Index σ]

namespace Channel

variable (C : Channel ι κ σ)

abbrev spec := design (cost 674) graphPace

def Before (i j : ι) : Prop :=
  C.time i < C.time j ∨ C.time i = C.time j ∧ C.stage i < C.stage j

structure OK (v : Venue) : Prop where
  wire_size : ‖Index.size ι‖ ≤ cost 675
  delivery_size : ‖Index.size κ‖ ≤ cost 675
  signal_size : ‖Index.size σ‖ ≤ cost 675

  time_var : Varies C.time
  stage_var : Varies C.stage
  src_var : Select C.src
  dst_var : Select C.dst
  degree_var : Select C.degree
  axis_var : Varies C.axis
  taps_var : Change C.taps

  bill_pre : Bill (spec.spatial v.b.Ω) C.pre (cost 674)
  bill_post : Bill (spec.spatial v.b.Ω) C.post (cost 674)
  bill_sense : Bill (spec.box v.b) C.sense (cost 674)
  bill_act : Bill (spec.box v.b) C.act (cost 674)
  bill_mix : Bill (spec.spatial v.b.Ω) (Function.uncurry C.mix) (cost 674)
  bill_pin : Bill (spec.spatial v.b.Ω) (Function.uncurry C.pin) (cost 674)
  pre_support : ∀ i, Inside v.b.Ω v.Q (C.pre i)
  post_support : ∀ i, Inside v.b.Ω v.Q (C.post i)
  sense_support : ∀ i, v.b.Holds v.Q (C.sense i)
  act_support : ∀ k, v.b.Holds v.R (C.act k)

  decision : ∀ i, Decision (C.time i)
  stage_one : ∀ i, 1 ≤ C.stage i
  stage_unit : ∀ i, ‖C.stage i‖ ≤ 1
  stage_gap : ∀ i j, C.stage i < C.stage j → 4 * C.stage i ≤ C.stage j
  lower : ∀ i, C.lower i ∈ Icc 2 6
  upper : ∀ i, C.upper i ∈ Icc 2 6
  degree : ∀ i, C.degree i ≤ 4
  gain : ∀ i, C.upper i + 2 ≤ C.lower i + C.degree i
  axis : ∀ i, ‖C.axis i‖ ≤ 1

  -- Connectivity, regularity levels, and timing.
  connect : ∀ i j, ∀ x ∈ v.b.Ω, C.mix i j x ≠ 0 →
    C.dst j = C.src i ∧ C.lower i ≤ C.upper j ∧ C.Before j i
  reads : ∀ i, ∀ p ∈ v.b.slab wide, C.sense i p ≠ 0 →
    C.lower i ≤ 3 ∧ p.1 < C.time i - gap 686
  plays : ∀ k, ∀ p ∈ v.b.slab wide, C.act k p ≠ 0 →
    5 ≤ C.upper (C.taps k) ∧ C.time (C.taps k) + gap 686 < p.1

/-! ### Operation -/

def external (c : Contest σ) (i : ι) (x : AsymptoticVector3) : 𝓡 :=
  total (fun a => C.pin i a x * c.signal a)

/-- Source value from displacement, signal and returns. The `mix`
term uses only returns from earlier transmissions. -/
def source (w : View) (c : Contest σ) (z : FieldOn AsymptoticVector3)
    (ret : ι → AsymptoticVector3 → 𝓡) (i : ι) (x : AsymptoticVector3) : 𝓡 :=
  w.g.readout start finish (w.dir (C.src i)) (C.sense i) z x + C.external c i x +
    total (fun j => C.mix i j x * ret j x)

def send (v : Venue) (w : View) (c : Contest σ) (s : Team) (m : FieldOn AsymptoticVector3) :=
  C.source w c (w.g.response v.b.Ω start s.Q m)

def gate (v : Venue) (w : View) (i : ι) :=
  (w.g.shot (C.time i)).gate v.b.Ω (w.dir (C.src i)) (w.dir (C.dst i))
    (C.pre i) (C.post i) (C.axis i) (C.degree i)

def deliver (w : View) (k : κ) :=
  w.g.L.cmd start (w.dir (C.dst (C.taps k))) (C.act k)

/-- Delivered stress: actuator k uses the return from its wire
`C.taps k`. -/
def stress (w : View) (ret : ι → AsymptoticVector3 → 𝓡) (p : Event) : AsymptoticMatrix3 :=
  total (fun k => ret (C.taps k) p.2 • C.deliver w k p)

/-! ### Stability in the smooth world -/

/-- Candidate with errors of size `e`, both in the momentum equation
and as gate faults. -/
structure Candidate (v : Venue) (g : Vie) (c : Contest σ) (s : Team)
    (m : FieldOn AsymptoticVector3) (ret : ι → AsymptoticVector3 → 𝓡) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  reg : RegularOn m v.b.dom
  support : v.b.Holds v.R m
  store : Store v.b.Ω ret
  ret_support : ∀ i, Inside v.b.Ω v.Q (ret i)

  momentum : ∃ err, Tab ((plain 4).box v.b) err e ∧ v.b.Holds v.R err ∧
    EqOn m (g.L.passive start
      (g.force (g.vo v.b.Ω s.Q m) (C.stress (smoothView g) ret) + err))
      (v.b.slab span)
  faults : ∀ i, Tab ((plain (C.upper i)).spatial v.b.Ω)
    (ret i - C.gate v (smoothView g) i (C.send v (smoothView g) c s m ret i)) e

structure Estimate (v : Venue) (g : Vie) (c : Contest σ) (s : Team)
    (m : FieldOn AsymptoticVector3) (ret : ι → AsymptoticVector3 → 𝓡) (e : ℝ) : Prop where
  state : Tab ((plain 4).box v.b) m (cost 675 * (c.size ⊔ e))
  returns : ∀ i, Tab ((plain (C.upper i)).spatial v.b.Ω) (ret i) (cost 675 * (c.size ⊔ e))
  sends : ∀ i, Tab ((plain (C.lower i)).spatial v.b.Ω)
    (C.send v (smoothView g) c s m ret i) (cost 675 * (c.size ⊔ e))
  win : c.Win v s m (cost 675 * e)

def Stable (v : Venue) (g : Vie) (c : Contest σ) (s : Team) : Prop :=
  ∀ m ret e, C.Candidate v g c s m ret e → C.Estimate v g c s m ret e

end Channel

/-! ## The compiled law -/

/-- Per column: a station and sequencing time, TF-plane sensor and
actor profiles and a linear functional on the signal. -/
structure Panel (ι σ : Type) where
  station : ι → Station
  focus : ι → 𝓡
  sensor : ι → FieldOn AsymptoticMatrix3
  actor : ι → FieldOn AsymptoticMatrix3
  pin : ι → σ → AsymptoticVector3 → 𝓡

namespace Panel

variable (P : Panel ι σ)

abbrev spec (v : Venue) := v.pose (cost 697) (cost 800.4) finalPace

def dir (r : Cut) (i : ι) := r.v.dir (P.station i)

structure Program (v : Venue) (r : Cut) (f : ι → FieldOn AsymptoticMatrix3) : Prop where
  bill : Bill ((spec v).box v.b) f (cost 697)
  support : ∀ i, v.b.Holds v.Q (f i)
  plane : ∀ i, ∀ p ∈ v.b.slab wide, STF (f i p) ∧
    f i p *ᵥ r.v.g.L.direction (P.dir r i) p = 0

structure OK (v : Venue) (r : Cut) : Prop where
  size : ‖Index.size ι‖ ≤ cost 697
  signal_size : ‖Index.size σ‖ ≤ cost 675
  station_var : Select P.station
  focus_var : Varies P.focus
  bill_pin : Bill ((spec v).spatial v.b.Ω) (Function.uncurry P.pin) (cost 697)

  sensor : P.Program v r P.sensor
  actor : P.Program v r P.actor
  timing : ∀ i, P.focus i ∈ Icc (hand 16) (finish - gap 612)
  sensor_guard : ∀ i, ∀ p ∈ v.b.slab wide, P.sensor i p ≠ 0 →
    p.1 < P.focus i - gap 697
  actor_guard : ∀ i, ∀ p ∈ v.b.slab wide, P.actor i p ≠ 0 →
    P.focus i + gap 697 < p.1 ∧ p.1 < finish - gap 680.9

def external (c : Contest σ) (i : ι) (x : AsymptoticVector3) : 𝓡 :=
  total (fun a => P.pin i a x * c.signal a)

def hear (r : Cut) (i : ι) :=
  r.v.g.L.cmdTF finish (P.dir r i) (P.sensor i)

def play (r : Cut) (i : ι) :=
  r.v.g.L.cmdTF start (P.dir r i) (P.actor i)

def value (r : Cut) (c : Contest σ) (z : FieldOn AsymptoticVector3)
    (i : ι) (x : AsymptoticVector3) : 𝓡 :=
  r.v.g.listen start finish (P.hear r i) z x + P.external c i x

/-- Delivered stress: station slice mask enters *here*. -/
def delivery (r : Cut) (c : Contest σ)
    (z : FieldOn AsymptoticVector3) (p : Event) : AsymptoticMatrix3 :=
  total (fun i =>
    (r.mask (P.station i) p.2 * P.value r c z i p.2) • P.play r i p)

def stress (v : Venue) (r : Cut) (c : Contest σ) (s : Team) (m : FieldOn AsymptoticVector3) :=
  P.delivery r c (r.v.g.response v.b.Ω start s.Q m)

structure Candidate (v : Venue) (r : Cut) (c : Contest σ) (s : Team)
    (m : FieldOn AsymptoticVector3) (e : ℝ) : Prop where
  -- Any coarse-band amplitude. Stability bounds it from the input and high-tier residue.
  band : ∃ M, Tab ((body 0).box v.b) m M
  support : v.b.Holds v.W m
  residue : Tab ((body 7).box v.b)
    (r.v.g.residue v.b.Ω start s.Q m (P.stress v r c s m)) e

def Stable (v : Venue) (r : Cut) (c : Contest σ) (s : Team) : Prop :=
  ∀ m e, P.Candidate v r c s m e →
    Tab ((body 0).box v.b) m (cost 697 * (c.size ⊔ e)) ∧
    c.Win v s m (cost 697 * e)

end Panel

/-- Compiler: one panel works for **all** contests and teams,
in a matched pair of geometries. -/
class CompilerLaw : Prop where
  produce {v g r} : Matchup v g r →
    ∀ {ι κ σ : Type} [Index ι] [Index κ] [Index σ] (C : Channel ι κ σ), C.OK v →
    ∃ P : Panel (ι ⊕ κ) σ, P.OK v r ∧
      ∀ (c : Contest σ) (s u : Team), c.OK → c.Match v s u →
        C.Stable v g c s → P.Stable v r c u

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
