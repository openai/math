module

public import OAI.Geometry.PlaneColoring.Book.Gap

/-!
# Angular sweep contexts

Shared between sweeps on nodes, edges, and telescope scenes. A context fixes
a coarse description of a configuration, and reads an angular word over an
alphabet (e.g., pairs of pipe codes and a gap code). Different configurations
in the same context need not have the same word! Sweeps constrain which
letters can occur, which pairs at which gaps, etc.

Here we isolate the setup for such a context-dependent word and define its
actuality predicates. All angles passed as arguments are physical. Gaps for
words and for tunes are written in potentially different frames.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD

/-- Up to four endpoints in a sweep. -/
abbrev EndId := BitVec 2

/-- One or two gaps from fixed pins. Unused entries zero. -/
structure Zone where
  da : GapI
  db : GapI
deriving Repr, DecidableEq, Inhabited, Codec

/-- Static context and alphabet data (`K`: context key, `A`: alphabet,
`M`: compulsory mark index). These functions must evaluate scalarly. -/
structure Params (K A M : Type) where
  /-- Read this endpoint. -/
  used : K → EndId → Bool
  ty : K → EndId → Ty
  /-- Endpoint frame reflected relative to ambient? -/
  rev : K → EndId → Bool
  pipe : K → EndId → A → Q
  useA : K → Bool
  useB : K → Bool := fun _ => false
  /-- From pin A to pin B in ambient frame (if using B). -/
  pins : K → GapI := fun _ => 0
  zone : K → A → Zone
  mark : K → M → Bool
  hit : K → M → A → Bool
  twice : K → M → Bool

def diff (g : GI) (a b : Ang) : GapI :=
  gapI (g.frame.sgn (gap a b))

variable {H : Cover} {K A M : Type}

/-- Configurations realizing these context data. `read` is the word over `A`
at physical angles; `view` (at used endpoints) records how to read a
component pipe; `ambient` sets orientation for word gaps (need not be valid).
Using B requires A. In each configuration pins in use are fixed angles. -/
structure Setup (s : Score H) (K A M : Type) extends Params K A M where
  Config : Type
  key : Config → K
  view : Config → EndId → View s
  ambient : Config → GI
  pinA : Config → Ang := fun _ => 0
  pinB : Config → Ang := fun _ => 0
  read : Config → Ang → A
  ty_ok (c i) : used (key c) i → ty (key c) i = (view c i).ty
  rev_ok (c i) : used (key c) i →
    rev (key c) i = xor (view c i).f.rev (ambient c).rev
  pipe_ok (c i) (a) : used (key c) i →
    pipe (key c) i (read c a) = (view c i).pipe a
  pins_ok (c) : useB (key c) →
    useA (key c) ∧ pins (key c) = diff (ambient c) (pinA c) (pinB c)
  zone_ok (c a) :
    zone (key c) (read c a) =
      ⟨if useA (key c) then diff (ambient c) (pinA c) a else 0,
       if useB (key c) then diff (ambient c) (pinB c) a else 0⟩
  mark_ok (c m) : mark (key c) m →
    ∃ a, hit (key c) m (read c a) ∧
      (twice (key c) m → ∃ b, b ≠ a ∧ hit (key c) m (read c b))

variable {s : Score H}

abbrev SlotId := BitVec 3

def SlotId.valid (j : SlotId) : Bool := j.ult 6

def SlotId.flip (j : SlotId) : SlotId := if j == 0 then 0 else 6-j

structure Six (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
deriving Repr, DecidableEq, Inhabited, Codec

def Six.of {α} (f : SlotId → α) : Six α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩

def Six.get {α} (x : Six α) (j : SlotId) : α :=
  if j == 0 then x.a0 else if j == 1 then x.a1 else if j == 2 then x.a2
  else if j == 3 then x.a3 else if j == 4 then x.a4 else x.a5

abbrev Tune := Six Q

def Tune.turn (t : Tune) (g : GI) : Tune :=
  Six.of fun j => g.q (t.get (if g.rev then j.flip else j))

def shift (g : GI) (a : Ang) (j : SlotId) : Ang :=
  a + g.frame.sgn (j.toNat : Ang)

/-- Pipes in the six directions starting at `a`, positive order in this view. -/
def tune (v : View s) (a : Ang) : Tune :=
  Six.of fun j => v.pipe (shift v.f a j)

namespace Setup

variable (w : Setup s K A M)

def Has (k : K) : Prop :=
  ∃ c, w.key c = k

def Sym (k : K) (x : A) : Prop :=
  ∃ c a, w.key c = k ∧ w.read c a = x

def Pair (k : K) (x : A) (d : GapI) (y : A) : Prop :=
  ∃ c a b, w.key c = k ∧ w.read c a = x ∧ diff (w.ambient c) a b = d ∧ w.read c b = y

/-- An arc in a parallel staff reading the endpoint `i` component of the word.
Tune is in view order; zone is that at the initial angle (slot 0). -/
def Beat (k : K) (i : EndId) (t : Tune) (z : Zone) : Prop :=
  w.used k i ∧ ∃ c a, w.key c = k ∧ tune (w.view c i) a = t ∧ w.zone k (w.read c a) = z

end Setup

end OAI.Geometry.PlaneColoring.Angular
