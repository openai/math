module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterGain
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Relay lines (Logic.1)

Adjust the price of a weak signal by driving it through a sequence
of relays, each powered by two strong master banks. The ideal operation
is a composition of screen-label mappings and multiplications by masks.

* Exact timing is possible even requiring calibration: prices at
  intermediate hops can be fixed to the linear interpolation by adjusting
  the driving pump prices (within a small slack).
* On the last hop one can request an extra calibration reserve (overdrive).
* We use one gate shape throughout with positive sign on the signal.
* The default geometry is in `Relay.basic`. Geometry including choice of screen
  normal and label map can be configured per hop.

This file defines `Line.layout` and `Good` (valid request).
`Circuit.Active` defines the corresponding witnesses and operations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

open scoped Price

/-- Configuration of one relay step. The signal is always on input 0.
`P` collision, `τ` screen covector, `tx` outgoing transmission.
Inputs 1 and 2 are strong pumps, targeted at a Gaussian profile;
`amp` is a calibration factor on the first pump. -/
structure Config where
  P : Collision 3
  τ : X 4
  tx : Tx
  amp : ℂ := 1
deriving Inhabited

/-- Collision with opposite ray pairs in a center-of-momentum frame. -/
def model : Collision 3 :=
  let s := Real.sqrt 2 / 2
  let mk (x z : ℝ) : Label :=
    ⟨![x, 0, z], 1, ![z, 0, -x], ![0, 1, 0]⟩
  ⟨![mk s s, mk (-s) (-s), mk 0 (-1)], mk 0 1⟩

def dt : X 4 := ![1, 0, 0, 0]

def basic : Config where
  P := model
  τ := dt
  tx := ⟨Mat.one 3, 0, Mat.one 2⟩

/-- Row shape; key `[]`. -/
def shape : Far.StarGate 3 := .shared {[]} (some 0)

def row := shape.row []

abbrev leaf : Fin 3 → Addr := row.leaf

/-- Pump index: `false` for the + pump, `true` for the − pump. -/
def leg (i : Bool) : Fin 3 := if i then 2 else 1

/-- Bundle three inputs by local port label. -/
def bundle {α : Type*} (x : α) (u : Bool → α) (a : Addr) : α :=
  if a = leaf 1 then u false
  else if a = leaf 2 then u true
  else x

def Config.label (c : Config) (a : Addr) : Label :=
  if a = row.out then c.P.out
  else bundle (c.P.leaf 0) (c.P.leaf ∘ leg) a

def gaussian (x : X 3) : ℂ :=
  Real.exp (-Real.pi * (x ⬝ᵥ x))

def Config.target (c : Config) (i : Bool) : X 3 → ℂ :=
  if i then gaussian else fun x => c.amp * gaussian x

/-- One hop, comprising a relay gate with outgoing wire,
and the pump drives for the gate. -/
structure Hop where
  region : Addr
  input : Socket
  output : Socket
  ticks : ℤ
  extra : ℝ
  cfg : Config
deriving Inhabited

/-- A relay chain request. Endpoints (including their prices),
timing (number of epochs from input to output), and `extra` (ask for
a factor `K^extra` on top of the gain for the price change).
See `Good` below. -/
structure Line where
  region : Addr
  input : Socket
  output : Socket
  ticks : ℤ
  extra : ℝ := 0
  cfg : ℕ → Config := fun _ => basic
deriving Inhabited

section
variable [Epoch] [Cur]

def Config.phase (c : Config) : Quad4 :=
  .screen c.τ (Ep.K.val ^ Ep.χ)

namespace Hop
variable (h : Hop)

/-- Driving pump price to enforce
`gate.gainExp [] = Ep.χ / 2 + h.extra`. -/
def price : ℝ :=
  (1 - Ep.a + h.output.price - h.input.price +
    Ep.delay h.ticks - Ep.χ / 2 - h.extra) / 2

/-- Internal socket for a pump drive. -/
def pump (i : Bool) : Socket where
  id := h.region.slot i
  zone := .bank
  strong := true
  price := h.price
  thick := false

def bankRegion (i : Bool) : Addr :=
  (h.region.child false).child i

def bank (i : Bool) : Layout :=
  Master.layout (h.bankRegion i) (h.pump i) (h.cfg.target i)

def gate : Gate where
  addr := h.region.child true
  zone := h.output.zone
  detect := false
  ins := shape.ins
  outs := shape.outs
  consumes := bundle h.input h.pump
  emits := fun _ => .link h.output h.ticks
  label := h.cfg.label
  chirp := shape.chirps h.cfg.label fun _ => h.cfg.phase
  tx := fun _ => h.cfg.tx
  recipe := shape.recipe

def layout : Layout :=
  (h.bank false + h.bank true) + {h.gate}

end Hop

/-- Number of relay stages: total delay (log units) divided by `2.03 b`, rounded up. -/
def rounds (ticks : ℤ) : ℕ :=
  ⌈Ep.delay ticks / (2.03 * Ep.b)⌉₊

namespace Line
variable (L : Line)

def count : ℕ := rounds L.ticks

/-- Elapsed ticks to a station. -/
def elapsed (n : ℕ) : ℤ :=
  ⌊(L.ticks : ℝ) * n / L.count⌋

def priceAt (n : ℕ) : ℝ :=
  L.input.price + (L.output.price - L.input.price) * n / L.count

def station (n : ℕ) : Socket :=
  if n = 0 then L.input
  else if n = L.count then L.output
  else {
    id := L.region.slot n
    zone := L.output.zone
    strong := false
    price := L.priceAt n
    thick := false
  }

def hop (n : ℕ) : Hop where
  region := L.region.child n
  input := L.station n
  output := L.station (n + 1)
  ticks := L.elapsed (n + 1) - L.elapsed n
  extra := if n + 1 = L.count then L.extra else 0
  cfg := L.cfg n

/-- Assembly of a line. -/
def layout : Layout :=
  ∑ n ∈ Finset.range L.count, (L.hop n).layout

end Line
end

/-! ## Validity conditions -/

open Ep (K)

/-- Valid step configuration.

* The collision itself is standard.
* Screen and wire geometry need only subpower margins; no translation.
* Calibration factors are standard. -/
structure Valid (c : ℋ Config) : Prop where
  fixed : ∃ P : Collision 3, P.Generic ∧ Ev (c.P = P)
  τ : K.Bd 0 c.τ
  positive (j : Far.RayId 3) : Ev (0 < c.τ ⬝ᵥ (c.P.atLeg j).ray)
  gap (j : Far.RayId 3) : K.Lo 0 (c.τ ⬝ᵥ (c.P.atLeg j).ray)
  tx : TxValid c.tx
  center : Ev (c.tx.d = 0)
  amp : ∃ z : ℂ, Ev (c.amp = z)

variable [Epoch]

/-- Interface and reserve request. No requirement on price order.
The input must fit the output zone. -/
structure Ends (i o : Socket) (extra : ℝ) : Prop where
  input : i.Accept o.zone
  weak : i.strong = false
  upper : i.price ≤ Ep.s ^ 2
  zone : o.zone ≠ .bank
  output : o.Emit o.zone
  extra : |extra| ≤ rowSlack

/-- Requirements on total delay. -/
structure Line.Timing [Cur] (L : Line) : Prop where
  lower : 500 * (Ep.b + |L.input.price - L.output.price|) ≤ Ep.delay L.ticks
  upper : Ep.delay L.ticks ≤ Epoch.big 17000000 ^ 4 * Ep.s

/-- Valid hop (including the viability of the drives). -/
structure GoodHop (h : ℋ Hop) : Prop where
  ends : Ev (Ends h.input h.output h.extra)
  delay : Ev (2.02 * Ep.b ≤ Ep.delay h.ticks ∧ Ep.delay h.ticks ≤ 2.05 * Ep.b)
  price : Ev (Ep.b + 1 ≤ h.price ∧ h.price ≤ 2 * Ep.b)
  cfg : Valid h.cfg

/-- Valid line request. -/
structure Good (L : ℋ Line) : Prop where
  ends : Ev (Ends L.input L.output L.extra)
  timing : Ev L.Timing
  cfg : ∀ n : ℋ ℕ, Ev (n < L.count) → Valid (L.cfg n)

/-- Upper bound on relay stages. -/
@[price_unfold] def maxCount : ℕ := Epoch.num 17000000 ^ 5

/-- Upper bound on depth of a relay chain including pump drives. -/
@[price_unfold] def depth : ℕ := Epoch.num 17000000 ^ 10

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
