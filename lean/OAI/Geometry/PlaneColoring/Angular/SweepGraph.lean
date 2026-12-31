module

public import OAI.Geometry.PlaneColoring.Angular.GapOperations
public import OAI.Geometry.PlaneColoring.Angular.SweepHypotheses
public import OAI.Geometry.PlaneColoring.Angular.SeededReachability

/-!
# Sweep graphs

The anchor is an angle, at which we either condition on the occurrence of
a specific symbol of the word, or simply take the anchor to be pin A.

Serial walk: make one full circuit starting at the anchor, in ambient
positive order. Each arc is the reading at an angle along the way; includes
the (ambient) gap from the anchor; seed means at the anchor itself. Keys at
left/right ends of the arc indicate tones and open cells for gap data.

Parallel walk at one endpoint: go from anchor through 1/6 of a full turn,
in ambient positive order. Each arc records all six slotted pipes (in the
view's order) along with zone and gap from anchor (in ambient frame); arcs
are either at the anchor itself (seed) or strictly in the first open sextant
from anchor. Keys similar to serial walk except: on seed arcs, the right key
is at anchor but the left key is taken +1 away (reading the slotted data
rotated by ±1 and with shifted zone).

Actuality doesn't require uniqueness or determinism of a walk; rather, we
show that every arc from a genuine reading belongs to some walk like this.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD

structure Four (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
deriving DecidableEq, Repr, Inhabited, Codec

variable {α : Type}

def Four.of (f : EndId → α) : Four α :=
  ⟨f 0, f 1, f 2, f 3⟩

def Four.get (x : Four α) (i : EndId) : α :=
  if i == 0 then x.a0 else if i == 1 then x.a1 else if i == 2 then x.a2 else x.a3

theorem Four.get_of (f : EndId → α) (i : EndId) : (of f).get i = f i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases this with rfl|rfl|rfl|rfl <;> rfl

theorem Four.ext {x y : Four α} (h : ∀ i, x.get i = y.get i) : x = y := by
  cases x; cases y; rw [mk.injEq]
  exact ⟨h 0, h 1, h 2, h 3⟩

structure Column (A : Type) where
  has : Bool
  val : A
deriving DecidableEq, Repr, Inhabited, Codec

structure SArc (A : Type) where
  x : A
  d : GapI
deriving DecidableEq, Repr, Inhabited, Codec

structure PArc where
  t : Tune
  z : Zone
  d : GapI
deriving DecidableEq, Repr, Inhabited, Codec

structure SKey where
  tones : Four Tone
  cells : Cells
  d : SlotId
deriving DecidableEq, Repr, Inhabited, Codec

structure PKey where
  tones : Six Tone
  cells : Cells
deriving DecidableEq, Repr, Inhabited, Codec

variable {K A M : Type}

def SArc.seed (r : SArc A) : Bool := r.d == 0
def PArc.seed (r : PArc) : Bool := r.d == 0

namespace Params
variable (p : Params K A M)

def stones (k : K) (x : A) (side : Bool) : Four Tone :=
  .of fun i => if p.used k i then tone (p.pipe k i x) (side ^^ p.rev k i) else 0

def ptones (k : K) (i : EndId) (t : Tune) (side : Bool) : Six Tone :=
  .of fun j => tone (t.get j) (side ^^ p.rev k i)

def skey (k : K) (r : SArc A) (side : Bool) : SKey :=
  ⟨p.stones k r.x side, p.cells k (p.zone k r.x) side, cell r.d side⟩

def pkey (k : K) (i : EndId) (r : PArc) (side : Bool) : PKey :=
  let rot := r.seed && !side
  let tones := p.ptones k i r.t side
  ⟨if rot then (if p.rev k i then tones.rot 5 else tones.rot 1) else tones,
   p.cells k (if rot then p.shiftZone k r.z 1 else r.z) side⟩

def phush (k : K) (i : EndId) (y : PKey) : PArc :=
  ⟨.of fun j => hush (p.ty k i) (y.tones.get j), p.openZone k y.cells, 1⟩

end Params

namespace Setup

variable {H : Cover} {s : Score H}
variable (w : Setup s K A M)

def Anchor (col : Column A) (c : w.Config) (a : Ang) : Prop :=
  if col.has then w.read c a = col.val else a = w.pinA c

def sarc (c : w.Config) (a b : Ang) : SArc A :=
  ⟨w.read c b, diff (w.ambient c) a b⟩

def parc (c : w.Config) (i : EndId) (a b : Ang) : PArc :=
  ⟨tune (w.view c i) b, w.zone (w.key c) (w.read c b), diff (w.ambient c) a b⟩

def Serial (k : K) (col : Column A) (r : SArc A) : Prop :=
  ∃ c a b, w.key c = k ∧ w.Anchor col c a ∧ w.sarc c a b = r

def Parallel (k : K) (col : Column A) (i : EndId) (r : PArc) : Prop :=
  w.used k i ∧ (r.d = 0 ∨ r.d = 1) ∧
    ∃ c a b, w.key c = k ∧ w.Anchor col c a ∧ w.parc c i a b = r

abbrev SReach (k : K) (col : Column A) : Bool → SKey → Prop :=
  Reach (w.Serial k col) SArc.seed (w.skey k)

abbrev PReach (k : K) (col : Column A) (i : EndId) : Bool → PKey → Prop :=
  Reach (w.Parallel k col i) PArc.seed (w.pkey k i)

abbrev sμ (k : K) (col : Column A) : Bool → SKey → Nat :=
  μ (w.Serial k col) SArc.seed (w.skey k)

abbrev pμ (k : K) (col : Column A) (i : EndId) : Bool → PKey → Nat :=
  μ (w.Parallel k col i) PArc.seed (w.pkey k i)

end Setup
end OAI.Geometry.PlaneColoring.Angular
