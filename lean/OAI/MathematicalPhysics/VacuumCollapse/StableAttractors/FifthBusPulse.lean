module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCircuitInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusReply

/-!
# The signal-flow plan of the feedback bus

This is the main board before filling in any pump production
or timing relay details. Inputs and outputs below describe connections
through receipt.

* `In`: a memory cut or one side of a detector; `Out`: a memory or drive.
* `Stream`: a chain of reset pieces, perhaps preceded by a smoother.
* `Calc`: computing node (main gate, with tokens attached).
* `Node`: computing node or relay line.
* `Wire`: internal wires and memory inputs.
* `Route`: through fan − branch line − collect, with specified delay and sign.

Socket prices reflect derating and are for the circuit, as opposed to
the external scalar program. Each computing node advances the signal
price by `2*wBus`, and each line restores to `wBus`. Wire durations at
computing nodes are all `beatShift`; we lengthen routes to exact desired
delays using branch lines.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Ep

variable [Epoch]

/-- Number of pieces in each reset. -/
def resetCount : ℕ := Epoch.num 5000000

/-- Duration between main beats. -/
def beatShift : ℋ ℤ := ⌈b * Real.log K.val / Δ⌉

end Ep
end

namespace Fifth.Bus

variable [Epoch]

/-- For every lag we have full route coverage. -/
@[ext] structure Route where
  src : In
  dst : Out
  lag : ℤ
  /-- True sends the conjugate. -/
  flip : Bool
deriving DecidableEq, Inhabited

/-- Reset stream. -/
inductive Stream where
  | head (i : In)
  | tail (o : Out)
deriving DecidableEq, Inhabited

/-- Computing nodes. -/
inductive Calc where
  | detect (p : Probe)
  | one (s : Stream) (n : ℕ)
  | fan (i : In)
  | collect (o : Out)
deriving DecidableEq, Inhabited

/-- Relay lines. -/
inductive Cable where
  | branch (r : Route)
  | restore (o : Out)
deriving DecidableEq, Inhabited

abbrev Node := Calc ⊕ Cable

inductive Wire where
  | chain (s : Stream) (n : ℕ)
  | send (r : Route)
  | drain (r : Route)
deriving DecidableEq, Inhabited

instance : Encodable Route :=
  Encodable.ofLeftInverse
    (fun r => (r.src, r.dst, r.lag, r.flip))
    (fun (i, o, d, b) => ⟨i, o, d, b⟩) (fun _ => rfl)

instance : Encodable Stream :=
  Encodable.ofLeftInverse
    (fun | .head i => Sum.inl i | .tail o => Sum.inr o)
    (Sum.elim .head .tail) (by rintro (_|_) <;> rfl)

instance : Encodable Calc :=
  Encodable.ofLeftInverse (α := Probe ⊕ (Stream × ℕ) ⊕ In ⊕ Out)
    (fun
      | .detect p => .inl p
      | .one s n => .inr (.inl (s, n))
      | .fan i => .inr (.inr (.inl i))
      | .collect o => .inr (.inr (.inr o)))
    (Sum.elim .detect (Sum.elim (fun (s, n) => .one s n) (Sum.elim .fan .collect)))
    (by rintro (_|_|_|_) <;> rfl)

instance : Encodable Cable :=
  Encodable.ofLeftInverse
    (fun | .branch r => Sum.inl r | .restore o => Sum.inr o)
    (Sum.elim .branch .restore) (by rintro (_|_) <;> rfl)

instance : Encodable Wire :=
  Encodable.ofLeftInverse (α := Stream × ℕ ⊕ Route ⊕ Route)
    (fun
      | .chain s n => .inl (s, n)
      | .send r => .inr (.inl r)
      | .drain r => .inr (.inr r))
    (Sum.elim (fun (s, n) => .chain s n) (Sum.elim .send .drain))
    (by rintro (_|_|_) <;> rfl)

def region (t : Node) : Addr := Ep.busRoot.child t
def mainAddr (c : Calc) : Addr := (region (.inl c)).child true

/-- Common final wire index for streams. -/
def last : ℕ := 4 + 4*Ep.resetCount

namespace Stream

def start : Stream → ℕ
  | .head (.inr _) => 1
  | _ => 4

/-- Price level at stream entry. -/
def first : Stream → ℕ
  | .head (.inl _) => 0
  | _ => 1

/-- Have undergone this many computing steps since the last price reset. -/
def level (s : Stream) (n : ℕ) : ℕ :=
  s.first + (n - s.start)

end Stream

/-- Price after n computing steps. -/
def priceAt (n : ℕ) : ℝ := (1 + 2*(n : ℝ)) * Ep.wBus

namespace Wire

def level : Wire → ℕ
  | .chain s n => s.level n
  | .send r => (Stream.head r.src).level last + 1
  | .drain _ => 0

def thick : Wire → Bool
  | .chain _ n => decide (n%4 ≥ 2)
  | _ => false

def inside (w : Wire) : Socket where
  id := Ep.busRoot.slot w
  zone := .bus
  strong := false
  price := priceAt w.level
  thick := w.thick

def slot : Wire → Socket
  | .chain (.head (.inl i)) 4 => Ep.memSock i
  | w => w.inside

end Wire

def Stream.slot (s : Stream) (n : ℕ) : Socket := (Wire.chain s n).slot
def Route.send (r : Route) : Socket := (Wire.send r).slot
def Route.drain (r : Route) : Socket := (Wire.drain r).slot

def sink : Out → Socket := Sum.elim Ep.memSock Ep.driveSock

def Cable.input : Cable → Socket
  | .branch r => r.send
  | .restore o => (Stream.tail o).slot last

def Cable.output : Cable → Socket
  | .branch r => r.drain
  | .restore o => sink o

variable [Cur]

/-- Time from input mark to fanout gate. -/
def inputLag (i : In) : ℤ :=
  ↑((Stream.head i).level last) * Ep.beatShift

/-- Delay after final reset. -/
def restoreTicks : ℤ := Ep.B / 100

/-- Time from collect gate to output mark. -/
def outputLag : ℤ :=
  (1 + 4*(Ep.resetCount : ℤ)) * Ep.beatShift + restoreTicks

/-- Delay on branch line. -/
def Route.ticks (r : Route) : ℤ :=
  r.lag - inputLag r.src - Ep.beatShift - outputLag

def Cable.ticks : Cable → ℤ
  | .branch r => r.ticks
  | .restore _ => restoreTicks

/-! ## Finite plan -/

def targets : Finset Out := Finset.univ.disjSum Ep.drives

def delays : Finset ℤ := Finset.Icc ((Ep.B + 4) / 5) (20*Ep.B)

def routes : Finset Route :=
  (Finset.univ ×ˢ targets ×ˢ delays ×ˢ Finset.univ).image
    fun (i, o, d, b) => ⟨i, o, d, b⟩

def fromIn (i : In) : Finset Route := routes.filter (·.src = i)
def toOut (o : Out) : Finset Route := routes.filter (·.dst = o)

def streams : Finset Stream :=
  (Finset.univ.image .head) ∪ (targets.image .tail)

/-- Active steps on each stream. n divisible by 4: mask; else broad.
Steps 1–3, for detector streams, are the detector smoother;
the rest (4 through last-1, all streams) are the reset. -/
def Stream.steps (s : Stream) : Finset ℕ := Finset.Ico s.start last

def calcs : Finset Calc :=
  (Finset.univ.image .detect) ∪
  (streams.biUnion (fun s => s.steps.image (.one s))) ∪
  (Finset.univ.image .fan) ∪
  (targets.image .collect)

def cables : Finset Cable :=
  (routes.image .branch) ∪ (targets.image .restore)

def nodes : Finset Node := calcs.disjSum cables

def Calc.inputs : Calc → Multiset Socket
  | .detect _ => 0
  | .one s n => {s.slot n}
  | .fan i => {(Stream.head i).slot last}
  | .collect o => (toOut o).val.map Route.drain

def Calc.outputs : Calc → Multiset Socket
  | .detect p =>
    Finset.univ.val.map fun b => (Stream.head (.inr (p, b))).slot 1
  | .one s n => {s.slot (n+1)}
  | .fan i => (fromIn i).val.map Route.send
  | .collect o => {(Stream.tail o).slot 4}

def inputs : Node → Multiset Socket
  | .inl c => c.inputs
  | .inr k => {k.input}

def outputs : Node → Multiset Socket
  | .inl c => c.outputs
  | .inr k => {k.output}

end Fifth.Bus

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
