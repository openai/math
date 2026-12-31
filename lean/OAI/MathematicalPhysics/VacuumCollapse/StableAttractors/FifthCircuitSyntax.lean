module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitOptic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRecipe

/-!
# Gate/sockets: syntax for composing resonant circuits

Internal at one epoch; layout graph includes all gates, no cuts removed.
Layouts add (parallel composition); sockets wire any two endpoints that
name the same socket, with epoch delay specified on the sending end.
This permits allocating sublayouts separately and joining outputs to inputs.

* `Socket`, `Gate`, `Layout`: pure syntax.
* `Layout.board`, `optic`, `book`: realize as `Board`, `Optic` and `Far.Book`.
* `Wiring`, `Flow`: combinatorial checks for a sublayout at an
  interface of input/output sockets.
* Allocation: hierarchical `Addr` spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Fifth

/-- Plant partition, applies to entire gate operation including outgoing legs.
`send false` is the early sender. -/
inductive Zone where
  | bank
  | dac
  | bus
  | send (late : Bool)
deriving DecidableEq, Inhabited

def Zone.Supply (z : Zone) : Prop := z = .bank ∨ z = .dac

/-- Scope order for builders. Either-sender scope allows either sender. -/
def Zone.Sub (z z' : Zone) : Prop :=
  match z with
  | .bank => True
  | .dac => z' ≠ .bank
  | .bus => z' = .bus
  | .send _ => ∃ i, z' = .send i

/-- Allowed direction of signal flow from producer zone to consumer zone,
besides restrictions on strong/weak and cuts. -/
def Zone.To (z z' : Zone) : Prop :=
  match z with
  | .bank => True
  | .dac => z' ≠ .bank
  | .bus => z' = .bus ∨ z' = .send true
  | .send _ => z' = z

/-- A connection. Producer and consumer agree on this entire record.
For the circuit equation the receiving cut (incoming to destination
interaction) is where traces are compared; the wire's optical track
continues even beyond that interaction. -/
@[ext]
structure Socket where
  id : Addr
  /-- Producer zone. -/
  zone : Zone
  /-- Keep this input in comparison, even at the consuming gate.
  All internal links of the master bank are strong. -/
  strong : Bool
  /-- Effective price at receipt (including any derating for the
  high-price detectors). -/
  price : ℝ
  /-- For Far filters. -/
  thick : Bool
  /-- A feedback cut. Drive wires (Bus → actuator sender) have this
  flag false, though we can open these too. -/
  cut : Bool := false
deriving DecidableEq, Inhabited

def Socket.Osc (s : Socket) : Prop := s.cut = true ∧ s.zone.Supply

/-- A target of an output port. -/
inductive Emission where
  | free
  | print (late : Bool)
  | link (socket : Socket) (shift : ℤ)
deriving DecidableEq, Inhabited

/-- One interaction (and outgoing legs).
The port-indexed data have their physical meaning on designated
ports. Whole records (not restrictions) identify gates in a layout.
The `label`, `chirp` and wire `tx` fields encode the optical
prescription (in abstract Minkowski coordinates);
`recipe` specifies the intended resonances. -/
structure Gate where
  addr : Addr
  zone : Zone
  detect : Bool
  ins : Finset Addr
  outs : Finset Addr
  consumes : Addr → Socket
  emits : Addr → Emission
  label : Addr → Label
  chirp : Addr → Chirp
  /-- Read on linking output ports. -/
  tx : Addr → Tx
  recipe : Far.Recipe
deriving Inhabited

/-- An equipment layout or fragment thereof, to be repeated each epoch. -/
abbrev Layout := Multiset Gate

namespace Gate

variable (g : Gate)

def port (a : Addr) : Port := ⟨g.addr, a⟩

def ports : Finset Addr := g.ins ∪ g.outs

/-- Socket on emitted link; dummy value for non-links. -/
def sends (a : Addr) : Socket :=
  match g.emits a with | .link s _ => s | _ => default

def shift (a : Addr) : ℤ :=
  match g.emits a with | .link _ n => n | _ => 0

def links : Finset Addr :=
  g.outs.filter (fun a => g.emits a = .link (g.sends a) (g.shift a))

def Prints (a : Addr) (i : Bool) : Prop := a ∈ g.outs ∧ g.emits a = .print i

def Printing (a : Addr) : Prop := ∃ i, g.Prints a i

def take : Multiset Socket := g.ins.val.map g.consumes

def give : Multiset Socket := g.links.val.map g.sends

end Gate

namespace Layout

variable (l : Layout)

/-- Gate by address (external board interface). -/
def get (a : Addr) : Gate := Classical.epsilon fun g => g ∈ l ∧ g.addr = a

/-- Receiving port of a socket. -/
def recv (s : Socket) : Gate × Addr := Classical.epsilon fun p =>
  p.1 ∈ l ∧ p.2 ∈ p.1.ins ∧ p.1.consumes p.2 = s

/-- Emitter of a socket. -/
def send (s : Socket) : Gate × Addr := Classical.epsilon fun p =>
  p.1 ∈ l ∧ p.2 ∈ p.1.links ∧ p.1.sends p.2 = s

def dest : Emission → PortDest
  | .free => .free
  | .print i => .print i
  | .link s n => .link ((l.recv s).1.port (l.recv s).2) n

def node (g : Gate) : GateNode where
  ins := g.ins
  outs := g.outs
  dest a := l.dest (g.emits a)
  thick a := (g.sends a).thick
  detect := g.detect

/-- Optical layout graph. Intended for a wired layout; then `get`, `recv`,
`send` have unambiguous results on the relevant data. -/
def board : Board where
  gates := (l.map Gate.addr).toFinset
  node a := l.node (l.get a)

def optic : Optic where
  label p := (l.get p.gate).label p.label
  chirp p := (l.get p.gate).chirp p.label
  tx p := (l.get p.gate).tx p.label

def book : Far.Book := fun a => (l.get a).recipe

def takes : Multiset Socket := l.bind Gate.take

def gives : Multiset Socket := l.bind Gate.give

/-- Hidden sockets, given boundary outputs. -/
def hidden (ys : Multiset Socket) : Multiset Socket := l.gives - ys

/-- Closed wiring. -/
structure Wired : Prop where
  addr : (l.map Gate.addr).Nodup
  balance : l.takes = l.gives
  nodup : l.gives.Nodup

end Layout

end Fifth
end

/-! ## Address spaces and validity -/

section
namespace Addr

variable {ι : Type*} [Encodable ι]

/-- Allocate an independent sublayout here. Children of different indices
(within a type) have disjoint subtrees. -/
def child (r : Addr) (i : ι) : Addr := Encodable.encode i :: 1 :: r

/-- Allocate a connection (socket id) in the subtree, outside every child. -/
def slot (r : Addr) (i : ι) : Addr := Encodable.encode i :: 0 :: r

def tree (r : Addr) : Set Addr := { a | r <:+ a }

def slots (r : Addr) : Set Addr := tree (0 :: r)

end Addr
end

namespace Fifth

/-- Wiring discipline in address region, with incoming/outgoing interface.
No uniqueness required on the interface itself; combinators enforce
freshness at the moment a shared socket becomes internal. -/
structure Wiring (r : Set Addr) (xs ys : Multiset Socket) (l : Layout) : Prop where
  addr : (l.map Gate.addr).Nodup
  gates : ∀ g ∈ l, g.addr ∈ r
  takes : l.takes = l.hidden ys + xs
  gives : l.gives = l.hidden ys + ys
  nodup : (l.hidden ys).Nodup
  slots : ∀ s ∈ l.hidden ys, s.id ∈ r

/-- Available by a round of forward propagation, starting with boundary
inputs and open cuts, using only gates of the sublayout. -/
def Ready (xs : Multiset Socket) (l : Layout) : ℕ → Socket → Prop
  | 0, s => s ∈ xs ∨ s.cut
  | n+1, s => (s ∈ xs ∨ s.cut) ∨
      ∃ g ∈ l, s ∈ g.give ∧ ∀ b ∈ g.take, Ready xs l n b

/-- Local certificate of the depth bound. -/
def Flow (xs : Multiset Socket) (d : ℕ) (l : Layout) : Prop :=
  ∀ s ∈ l.gives, Ready xs l d s

end Fifth

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
