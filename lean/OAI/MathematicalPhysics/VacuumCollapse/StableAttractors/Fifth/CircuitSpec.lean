module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarKinematics

/-!
# Static checks for circuits

* `GateValid`: local placement requests, charge clearance, price and
  zone disciplines.
* `Guard`: enforcement of filter triples at cut sockets.
* `Build`: compositional check in an address region at an interface.
* `LayoutValid`: requirements on the installed layout.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped Price

open Ep (K)

/-- Allowed affine label transmissions and polarization rotations. -/
structure TxValid (tx : ℋ Tx) : Prop where
  ok : Ev tx.Ok
  linear : K.Bd 0 tx.A
  inverse : K.Bd 0 tx.A.inv
  offset : K.Bd 0 tx.d

/-- Chirp coefficient bounds in width units. -/
structure ChirpBound (d : ℝ) (p : ℋ Chirp) : Prop where
  c : K.Bd d p.c
  b : K.Bd d p.b
  a : K.Bd d p.a

section Discipline

variable [Epoch]

/-- Minimum price of weak inputs/links in each zone. -/
def Zone.floor : Zone → ℝ
  | .bank => Ep.b
  | .dac => 800 * Ep.s
  | .bus => 200 * Ep.q * Ep.s
  | .send false => 0.20 * Ep.t * Ep.s
  | .send true => 200 * Ep.q * Ep.s

structure Socket.Accept (s : Socket) (z : Zone) : Prop where
  allowed : s.zone.To z
  bank : z = .bank → s.strong = true
  local_cut : s.cut = true → s.zone = z
  floor : s.strong = false → z.floor ≤ s.price

structure Socket.Emit (s : Socket) (z : Zone) : Prop where
  zone : s.zone = z
  cut : s.cut = true → z.Supply ∨ z = .bus
  strong : s.strong = true → z = .bank
  lower : Ep.b ≤ s.price
  upper : s.price ≤ Ep.s ^ 2
  floor : s.strong = false → z.floor ≤ s.price

def Gate.rowInputs (g : Gate) (k : Addr) : ℝ :=
  ∑ j, (g.consumes ((g.recipe.row k).leaf j)).price

/-- Slack for approximate calibrations and deratings in the row price test.
Large, but small compared to b. -/
@[price_unfold] def rowSlack : ℝ := Epoch.big 19000000

/-- Zoning, prices and strong/weak discipline.
Strong inputs are to be used also in the comparison evolution.
Outside bank, if there are any strong inputs require split (non-sum)
recipe, and every row has a weak input. This simplifies the comparison:
there (valid gate), words on strong inputs are already projected
in the Far charge system,
and cannot produce an outgoing-port harmonic of nonzero frequency.

Weak links have to observe the price floor of both endpoints
(`Emit`, `Accept`). For any link, pay its price **plus** the flight loss
by the inputs of **each** row producing it (up to slack). -/
structure Gate.Discipline [Cur] (g : Gate) : Prop where
  input : ∀ a ∈ g.ins, (g.consumes a).Accept g.zone
  output : ∀ a ∈ g.links, (g.sends a).Emit g.zone
  detect : g.detect = true → g.zone = .bus
  detector_weak : g.detect = true → ∀ a ∈ g.ins, (g.consumes a).strong = false
  prints : ∀ a i, g.Prints a i → g.zone = .send i
  print_unique : ∀ a b, g.Printing a → g.Printing b → a = b
  printer_weak : ∀ b, g.Printing b → ∀ a ∈ g.ins, (g.consumes a).strong = false
  pump : g.zone ≠ .bank → ∀ a ∈ g.ins, (g.consumes a).strong = true →
    g.recipe.isSum = false
  row_weak : g.zone ≠ .bank → ∀ k ∈ g.recipe.keys,
    ∃ j, (g.consumes ((g.recipe.row k).leaf j)).strong = false
  delay : ∀ a ∈ g.links, 1 ≤ Ep.delay (g.shift a) ∧ Ep.delay (g.shift a) ≤ 2.05 * Ep.b
  price : ∀ k ∈ g.recipe.keys, ∀ a ∈ g.links, (g.recipe.row k).out = a →
    (g.sends a).price + Ep.delay (g.shift a) ≤ g.rowInputs k + rowSlack

end Discipline

/-- Reserve (around `pole`) an angular neighborhood clear of all regular
directions. Use this pole for the printing direction if any. Also bound
all frequencies above and below. -/
def Gate.Room (g : Gate) (C : ℝ) (pole : X 3) : Prop :=
  len pole = 1 ∧
    (∀ a, g.Printing a → (g.label a).dir = pole) ∧
    ∀ a ∈ g.ports, C⁻¹ ≤ (g.label a).freq ∧ (g.label a).freq ≤ C ∧
      (¬ g.Printing a → C⁻¹ ≤ len ((g.label a).dir - pole))

def Small (n : ℋ ℕ) : Prop := K.Bd 0 (Nat.cast (R := ℝ) n)

/-- All local static checks on a gate. -/
structure GateValid [Epoch] (g : ℋ Gate) : Prop where
  discipline : Ev g.Discipline
  clear : Far.Clear K g.recipe g.ins g.outs g.label
  room : ∃ C : ℝ, 0 < C ∧ Ev (∃ d, g.Room C d)
  ports : Small g.ports.card
  keys : Small g.recipe.keys.card
  chirp : ∀ a : ℋ Addr, Ev (a ∈ g.ports) → ChirpBound Ep.χ (g.chirp a)
  slow : Ev (g.zone = .bank) → ∀ a : ℋ Addr,
    Ev (a ∈ g.ports) → ChirpBound 0 (g.chirp a)
  tx : ∀ a : ℋ Addr, Ev (a ∈ g.links) → TxValid (g.tx a)

/-! ## Filters

Certificates enforced at closed feedback cuts, ensuring every long
path encounters a filter triple (as in Far.1). They look a bounded
number of transitions forwards or backwards. Each step presents a
specific gate and wire endpoint in the current sublayout (uniqueness
will follow from final wiring). Checking continues for every choice
of transition through that endpoint.
-/

structure Turn where
  gate : Gate
  a : Addr
  b : Addr

def Turn.src (t : Turn) : Socket := t.gate.consumes t.a
def Turn.dst (t : Turn) : Socket := t.gate.sends t.b

def Turn.step (t : Turn) : Far.Step :=
  ⟨t.gate.label t.a, t.gate.label t.b⟩

def Turn.triple (p q r : Turn) : Far.Triple :=
  ⟨p.step, q.step, r.step, p.gate.tx p.b, q.gate.tx q.b⟩

def TurnGap (t : ℋ Turn) : Prop :=
  Far.PairGap K t.gate.recipe t.gate.ports t.gate.label t.a t.b

structure TripleGood (p q r : ℋ Turn) : Prop where
  thick : Ev (p.dst.thick ∧ q.dst.thick ∧ r.dst.thick = false)
  gap_p : TurnGap p
  gap_q : TurnGap q
  gap_r : TurnGap r
  det : K.Lo 0 (p.triple q r).det

def Behind (l : ℋ Layout) (s : ℋ Socket) (P : (ℋ Turn) → Prop) : Prop :=
  ∃ g : ℋ Gate, ∃ b : ℋ Addr,
    Ev (g ∈ l ∧ b ∈ g.links ∧ g.sends b = s) ∧
    ∀ a : ℋ Addr, Ev (a ∈ g.ins) → P ⟨g, a, b⟩

def Ahead (l : ℋ Layout) (s : ℋ Socket) (P : (ℋ Turn) → Prop) : Prop :=
  ∃ g : ℋ Gate, ∃ a : ℋ Addr,
    Ev (g ∈ l ∧ a ∈ g.ins ∧ g.consumes a = s) ∧
    ∀ b : ℋ Addr, Ev (b ∈ g.links) → P ⟨g, a, b⟩

def Behind3 (l : ℋ Layout) (s : ℋ Socket) : Prop :=
  Behind l s fun r =>
  Behind l r.src fun q =>
  Behind l q.src fun p =>
    TripleGood p q r

def Ahead3 (l : ℋ Layout) (s : ℋ Socket) : Prop :=
  Ahead l s fun p =>
  Ahead l p.dst fun q =>
  Ahead l q.dst fun r =>
    TripleGood p q r

/-- Immediately before or after this cut (optionally skipping the
first turn), certify a filter triple along any path extending that
far in that direction (once we have closed wiring). -/
inductive Guard (l : ℋ Layout) (s : ℋ Socket) : Prop
  | before : Behind3 l s → Guard l s
  | before4 : Behind l s (fun t => Behind3 l t.src) → Guard l s
  | after : Ahead3 l s → Guard l s
  | after4 : Ahead l s (fun t => Ahead3 l t.dst) → Guard l s

/-! ## Compositional validity and global validity -/

/-- Local validity, without zone scoping. -/
structure BoxPass [Epoch] (r : ℋ Addr) (xs ys : ℋ (Multiset Socket))
    (d : ℋ ℕ) (l : ℋ Layout) : Prop where
  wiring : Ev (Wiring r.tree xs ys l)
  flow : Ev (Flow xs d l)
  gate : ∀ g : ℋ Gate, Ev (g ∈ l) → GateValid g
  guard_cut : ∀ s : ℋ Socket, Ev (s ∈ l.hidden ys ∧ s.cut) → Guard l s
  size : Small l.card

/-- Compositional build judgment: a layout with specified interface
(inputs `xs`, outputs `ys`), flow depth `d`. Addresses for gates and hidden
sockets allocated below `r`. Only gates of zone in scope `z` (`Zone.Sub`).
Hidden cuts are guarded oscillator cuts (memory ports remain exposed).
-/
structure Build [Epoch] (z : ℋ Zone) (r : ℋ Addr) (xs ys : ℋ (Multiset Socket))
    (d : ℋ ℕ) (l : ℋ Layout) : Prop extends BoxPass r xs ys d l where
  scope : Ev (∀ g ∈ l, g.zone.Sub z)
  osc : Ev (∀ s ∈ l.hidden ys, s.cut → s.zone.Supply)

@[price_unfold] def depthMax [Epoch] : ℕ := Epoch.num 17000000 ^ 100

/-- Sufficient static conditions on layout of complete equipment. -/
structure LayoutValid [Epoch] (l : ℋ Layout) : Prop where
  wired : Ev l.Wired
  flow : Ev (Flow 0 depthMax l)
  gate : ∀ g : ℋ Gate, Ev (g ∈ l) → GateValid g
  guard_cut : ∀ s : ℋ Socket, Ev (s ∈ l.gives ∧ s.cut) → Guard l s
  size : Small l.card

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
