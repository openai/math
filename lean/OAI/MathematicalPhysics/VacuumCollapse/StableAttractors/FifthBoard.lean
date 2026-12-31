module

public import Mathlib.Data.Finset.Basic

/-! # The optical layout graph

The common combinatorics in the optical design and the circuit. See
Kit.1, Far.1. The design repeats at every epoch, so store only one epoch
with integer shifts on wires.

* An output port at a gate may start a wire, remain free, or send
  a direct printing beam to one of two epoch points. A wire feeds an
  input port at a gate, with an epoch shift.
* Each output port also identifies a **track**: even an unused output
  is accounted for, and a wire's track continues past its receiving
  gate.
* Probe rays do not count as ports/tracks.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Addresses, e.g. paths in a hierarchical layout. -/
abbrev Addr := List ℕ

/-- Port identifier: a gate and a label there. -/
@[ext]
structure Port where
  gate : Addr
  label : Addr
deriving DecidableEq, Inhabited

inductive PortDest where
  | free
  | print (second : Bool)
  | link (dst : Port) (shift : ℤ)
deriving DecidableEq, Inhabited

structure GateNode where
  ins : Finset Addr
  outs : Finset Addr
  dest : Addr → PortDest
  /-- Residual filter uses both thick and thin wires. -/
  thick : Addr → Bool
  /-- Is this a detector gate (for the probes)? -/
  detect : Bool
deriving Inhabited

/-- Finite layout of optical gates, with routing out of their output ports.
See the module doc and `Board.WF`. -/
structure Board where
  gates : Finset Addr
  node : Addr → GateNode
deriving Inhabited

namespace Board

variable (b : Board)

def HasIn (p : Port) : Prop :=
  p.gate ∈ b.gates ∧ p.label ∈ (b.node p.gate).ins

def HasOut (p : Port) : Prop :=
  p.gate ∈ b.gates ∧ p.label ∈ (b.node p.gate).outs

def HasPort (p : Port) : Prop := b.HasIn p ∨ b.HasOut p

def dest (p : Port) : PortDest := (b.node p.gate).dest p.label
def thick (p : Port) : Bool := (b.node p.gate).thick p.label

def Prints (p : Port) (i : Bool) : Prop :=
  b.HasOut p ∧ b.dest p = .print i

def Printing (p : Port) : Prop := ∃ i, b.Prints p i

def Regular (p : Port) : Prop := b.HasPort p ∧ ¬ b.Printing p

def dst (p : Port) : Port :=
  match b.dest p with | .link q _ => q | _ => default

def shift (p : Port) : ℤ :=
  match b.dest p with | .link _ s => s | _ => 0

/-- A wire, identified by its source. -/
def IsWire (p : Port) : Prop :=
  b.HasOut p ∧ b.dest p = .link (b.dst p) (b.shift p)

def src (p : Port) : Port :=
  Classical.epsilon (fun w => b.IsWire w ∧ b.dst w = p)

/-- Well-formed: wires bijectively feed the inputs; printing restrictions. -/
structure WF : Prop where
  separate : ∀ p, b.HasIn p → ¬ b.HasOut p
  target : ∀ p, b.IsWire p → b.HasIn (b.dst p)
  onto : ∀ p, b.HasIn p → ∃ w, b.IsWire w ∧ b.dst w = p
  inj : ∀ p q, b.IsWire p → b.IsWire q → b.dst p = b.dst q → p = q
  print_unique : ∀ p q, b.Printing p → b.Printing q → p.gate = q.gate → p = q
  not_detector : ∀ p, b.Printing p → (b.node p.gate).detect = false

variable {b : Board}

theorem WF.src_spec (h : b.WF) {p : Port} (hp : b.HasIn p) :
    b.IsWire (b.src p) ∧ b.dst (b.src p) = p :=
  Classical.epsilon_spec (h.onto p hp)

end Board

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
