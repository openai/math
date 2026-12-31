module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusPulse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TokenMake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.FactoryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Soft.ResetSoft

/-!
# Feedback bus hardware

Fills in the node plan (`Pulse`) with full gate layouts. This is the
choice made *before* tuning or programming, so all socket prices, chirps,
label matrices, wiring and timings are fixed here.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option autoImplicit false

open Ep (K χ)
open Far Far.StarGate

/-! ## Geometry prototypes -/

/-- Detector row label table condition. -/
def detectorOK (L : Addr → Label) : Prop :=
  Soft.Good (fun b => Soft.rays (pair.collision L (Soft.key b))) ∧
  ∀ k : Scale, Clear k pair.recipe pair.ins pair.outs L

def detectorLabel : Addr → Label := Classical.epsilon detectorOK

def broadStep : Step := ⟨Relay.model.leaf 2, Relay.model.out⟩

def broadTxOK (t : Tx × Tx) : Prop :=
  t.1.Ok ∧ t.2.Ok ∧ t.1.d = 0 ∧ t.2.d = 0 ∧
    Triple.det ⟨broadStep, broadStep, broadStep, t.1, t.2⟩ ≠ 0

def broadTx : Tx × Tx := Classical.epsilon broadTxOK

variable [Epoch]

/-! ## Computing gates -/

def Route.key (r : Route) : Addr := [Encodable.encode r]
def Route.ofKey (k : Addr) : Route := (Encodable.decode (k.headD 0)).getD default

/-- Signal position at the collect gate. -/
def Route.signal (r : Route) : Fin 3 := if r.flip then 2 else 0

def single : StarGate 3 := .shared {[]} none

namespace Calc

def root (c : Calc) : Addr := region (.inl c)

def sensor : Calc → Bool
  | .detect .. => true
  | _ => false

def screen : Calc → Bool
  | .detect .. => false
  | .one _ n => n%4 == 0
  | _ => true

def tx : Calc → Tx
  | .one _ n =>
    if n%4 = 1 then broadTx.1
    else if n%4 = 2 then broadTx.2
    else Relay.basic.tx
  | _ => Relay.basic.tx

variable [Cur]

def shape : Calc → StarGate 3
  | .detect .. => pair
  | .one .. => single
  | .fan i => .shared ((fromIn i).image Route.key) (some 0)
  | .collect o => .shared ((toOut o).image Route.key) none

def label (c : Calc) : Addr → Label :=
  if c.sensor then detectorLabel
  else c.shape.copies Relay.model [] (Real.log K.val)⁻¹

def chirp (c : Calc) : Addr → Chirp :=
  if c.screen then
    c.shape.chirps c.label fun _ => .screen (X.cons 1 0) (K.val ^ χ)
  else 0

/-- Input specification: `none` = token, else externally supplied. -/
def feed (c : Calc) (a : Addr) : Option Socket :=
  match c with
  | .detect .. => none
  | .one s n =>
    if a = single.leaf [] 2 then some (s.slot n) else none
  | .fan i =>
    if a = [] then some ((Stream.head i).slot last) else none
  | .collect _ =>
    let r := Route.ofKey a.tail
    if a = c.shape.leaf r.key r.signal then some r.drain else none

/-- Link each output. -/
def give : Calc → Addr → Socket
  | .detect p, a =>
    let b := a == pair.out (Soft.key true)
    (Stream.head (.inr (p, b))).slot 1
  | .one s n, _ => s.slot (n+1)
  | .fan _, a => (Route.ofKey a.tail).send
  | .collect o, _ => (Stream.tail o).slot 4

def tokens (c : Calc) : Finset Addr :=
  c.shape.ins.filter fun a => c.feed a = none

def tokenPrice (c : Calc) : ℝ :=
  Ep.wBus + (1 - Ep.a + Ep.delay Ep.beatShift - if c.screen then χ/2 else 0) /
    (if c.sensor then 3 else 2)

def token (c : Calc) (a : Addr) : Token where
  region := (c.root.child false).child a
  out := {
    id := c.root.slot a
    zone := .bus
    price := c.tokenPrice
    strong := false
    thick := false
  }

def gate (c : Calc) : Gate where
  addr := mainAddr c
  zone := .bus
  detect := c.sensor
  ins := c.shape.ins
  outs := c.shape.outs
  consumes a := (c.feed a).getD (c.token a).out
  emits a := .link (c.give a) Ep.beatShift
  label := c.label
  chirp := c.chirp
  tx _ := c.tx
  recipe := c.shape.recipe

def supplies (c : Calc) : Layout :=
  ∑ a ∈ c.tokens, (c.token a).layout

def layout (c : Calc) : Layout := c.supplies + {c.gate}

end Calc

/-! ## Complete assembly -/

variable [Cur]

def Cable.line (k : Cable) : Relay.Line where
  region := region (.inr k)
  input := k.input
  output := k.output
  ticks := k.ticks

def block : Node → Layout
  | .inl c => c.layout
  | .inr k => k.line.layout

def hardware : Layout := ∑ t ∈ nodes, block t

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus
