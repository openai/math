module

public import OAI.Geometry.PlaneColoring.Pipes.Trigger

/-!
# Kings and Queen SAT tests

A letter records the colors present. Label the colors A–F. Adjacent vertices x and y share the
residual pair CD. If AB is a blocker at x, then EF is a blocker at y. Phases are measured
forward from the direction xy.

Rows
* 0: moving mesh (with Wave rules), second phase sweeps.
  The reflection convention loses no generality; forces the initial mask.
* 1: with the second phase fixed, prove restrictions on the jump at this phase.
* 2: two principal jumps in order force a clash.
* 3–4: mesh with two additional jumps, forced by this clash; inconsistent.
* Queen: the two live triples are ACE,BDF. Can use Kings.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.PaletteCrossing

open Fan FiniteModel Pipes.Trigger

structure Symbols (s : Stage) extends TriggerSig s where
  king : s.Slot → V → Mask → Prop
  /-- Assume Kings in this stage? -/
  helm : s.Slot → Prop

variable {s : Stage} (f : Symbols s)

def has (i : s.Slot) (v : V) (p : Mask) : Prop :=
  ∀ c, p.has c → f.M i v c

structure Rules : Prop where
  base : Pipes.Trigger.Rules f.toTriggerSig
  remaining (v : V) (p q : Mask) : p.card = 2 → q.card = 2 → p.disj q →
    s.All fun i =>
      ¬ f.crown i v → ¬ f.m i v 5 → has f i v p → f.G i v q → f.king i v p
  exclusive (v : V) (d : D) (p : Mask) : Fan.Schema.Step s.lot v d →
    s.All fun i =>
      f.helm i → f.king i v p → ¬ f.king i (v.step d) p

abbrev X : V := rootV
abbrev Y : V := X.step 0

/-! ### Words and jumps -/

structure Word where
  mask : J → Prop
  bit : Bool → Prop
  /-- Bit one slot back -/
  prev : Bool → Prop

abbrev Jump := Bool → Word

def jump (i : s.Slot) (a : J) : Jump :=
  fun t => {
    mask k := f.A i X (dir k a) t 0
    bit j := if j then f.A i Y (dir 3 a) t 1 else f.A i X (dir 0 a) t 5
    prev j := if j then f.A i Y (dir 2 a) t 1 else f.A i X (dir 5 a) t 5
  }

namespace Word

def first (w : Word) : Prop := w.mask 2 ∧ w.mask 5
def last (w : Word) : Prop := w.mask 1 ∧ w.mask 4
def mid (w : Word) : Prop := ∀ k, k < 6 → ¬ w.mask k
def late (w : Word) : Prop := ¬ w.mask 2 ∧ ¬ w.mask 5
def sink (w : Word) : Prop := w.late ∧ ¬ w.mid ∧ ¬ w.last
def same (u v : Word) : Prop := ∀ j, u.bit j ↔ v.bit j

def transition (u v : Word) : Prop :=
  (u.first → v.first ∨ v.mid) ∧
  (u.mid → v.sink ∨ v.last ∨ v.mid ∧ u.same v) ∧
  (u.sink → v.sink) ∧
  (u.last → v.last) ∧
  (u.late → v.late)

end Word

def oriented (o : Jump) : Prop :=
  (o true).mask 4 → (o false).mask 2

def start (o : Jump) : Prop :=
  (o false).first ∧ (o true).first ∧ ¬ (o false).mask 3

def waves (b a : Jump) : Prop :=
  (b false).first ∧ (b true).mid ∧ (a false).mid ∧ (a true).last ∧
  (b true).same (a false)

def matchBit (o : Jump) (j : Bool) (w : Word) : Prop :=
  w.bit j ↔ (o false).bit j

def matchPrev (o : Jump) (j : Bool) (w : Word) : Prop :=
  w.prev j ↔ (o false).bit j

def clash (o b a : Jump) (j : Bool) : Prop :=
  ¬ matchBit o j (o true) ∧ matchBit o j (b false) ∧ ¬ matchPrev o j (a true)

def before (o : Jump) (j : Bool) (u : Jump) : Prop :=
  (u false).first ∧ (u true).first ∧ ¬ matchBit o j (u false) ∧ matchBit o j (u true)

def after (o : Jump) (j : Bool) (v : Jump) : Prop :=
  (v false).last ∧ (v true).last ∧ ¬ matchPrev o j (v false) ∧ matchPrev o j (v true)

/-! ### Tests -/

variable (i : s.Slot)

def pair : Prop :=
  has f i X 12 ∧ f.G i X 3 ∧ ¬ f.crown i X ∧
  has f i Y 12 ∧ ¬ f.crown i Y

def head : Prop :=
  f.G i Y 48 ∧ start (jump f i 0)

def initialTest : Prop :=
  pair f i →
  (∃ q : Mask, (q.card = 2 ∧ q.disj 12) ∧ f.G i Y q) →
  oriented (jump f i 0) →
  head f i

def jumpTest : Prop :=
  pair f i → head f i →
  Word.transition (jump f i 1 false) (jump f i 1 true)

def wavesTest : Prop :=
  pair f i → head f i →
  waves (jump f i 1) (jump f i 2) →
  ∃ j, clash (jump f i 0) (jump f i 1) (jump f i 2) j

def finalTest (j : Bool) : Prop :=
  pair f i → head f i →
  waves (jump f i 2) (jump f i 3) →
  clash (jump f i 0) (jump f i 2) (jump f i 3) j →
  before (jump f i 0) j (jump f i 1) →
  ¬ after (jump f i 0) j (jump f i 4)

def triple (v : V) (p : Mask) : Prop :=
  ¬ f.m i v 5 ∧ has f i v p ∧
  ∀ q : Mask, (q.card = 2 ∧ q.subset p) → ¬ f.G i v q

def queenTest (d : D) : Prop :=
  f.helm i → triple f i Y 21 → triple f i (X.step d) 42 →
  f.crown i X ∧ f.active i X 0

abbrev lot2 : Lot := 106
abbrev lot3 : Lot := 107
abbrev lot5 : Lot := 109
abbrev sweeping : Lot := 2147484010

def lot (r : Row) : Lot :=
  if r = 0 then sweeping
  else if r = 2 then lot3
  else if r = 3 ∨ r = 4 then lot5
  else lot2

def angled (d : D) : Prop :=
  d > 0 ∧ d < 24 ∧ d.j < 2

def angle (r : Row) : D := (r - 5).setWidth 6

def Query : Prop :=
  s.Check 29 lot (fun _ => 0) (fun r => r < 5 ∨ angled (angle r))
    (fun r i =>
      if r = 0 then initialTest f i
      else if r = 1 then jumpTest f i
      else if r = 2 then wavesTest f i
      else if r < 5 then finalTest f i (r == 4)
      else queenTest f i (angle r))

/-- To be proved via SAT. -/
def Verified : Prop :=
  ∀ {s : Stage} (f : Symbols s), Rules f → Query f

end OAI.Geometry.PlaneColoring.PaletteCrossing
