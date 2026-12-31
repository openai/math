module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPieces
public import Mathlib.Data.Finsupp.SMul

/-! # Resonance recipes and carrier charges (Far.1, Beam.4)

Pointwise (internal) combinatorics. See `Recipe.WF`, `Recipe.proj`,
`Recipe.Mixed`, `Charge.Valid`.

Here a slot is a port at a vertex (gate or print event). A track
is indexed by its founding port, but can meet multiple vertices;
see `Board.AtVertex`. The charges are defined to encode both a
carrier frequency at the interaction and its continuation, if any:
a word mixed modulo relation is non-propagating (null-gap test),
while an unmixed word gives the low charge or a harmonic which
follows a unique track.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Far

/-- One cubic or quartic row with `n` inputs, contributing with signs
`(+,...,+,−)`. Uses local port labels at a single gate. -/
@[ext] structure Row where
  n : ℕ
  leaf : Fin n → Addr
  out : Addr
deriving Inhabited

def sign {n : ℕ} (j : Fin n) : ℤ := if j.val + 1 = n then -1 else 1

/-- Gate resonance recipes:
* a **sum** consists of rows on disjoint sets of leaves (outputs
  can coincide);
* otherwise (**split**), outputs are distinct; sets of leaves
  are distinct but can overlap.

These suffice for single row, sum, split (fan), grid, or disjoint rows.
-/
@[ext] structure Recipe where
  isSum : Bool
  keys : Finset Addr
  row : Addr → Row
deriving Inhabited

def Recipe.empty : Recipe := ⟨false, ∅, fun _ => default⟩

structure Row.WF (r : Row) (ins outs : Finset Addr) : Prop where
  arity : r.n = 3 ∨ r.n = 4
  in_mem : ∀ j, r.leaf j ∈ ins
  out_mem : r.out ∈ outs
  inj : Function.Injective r.leaf

structure Recipe.WF (c : Recipe) (ins outs : Finset Addr) : Prop where
  disjoint : Disjoint ins outs
  row : ∀ i ∈ c.keys, (c.row i).WF ins outs
  sumIn : c.isSum = true → ∀ i ∈ c.keys, ∀ i' ∈ c.keys, ∀ j j',
    (c.row i).leaf j = (c.row i').leaf j' → i = i'
  splitOut : c.isSum = false → ∀ i ∈ c.keys, ∀ i' ∈ c.keys,
    (c.row i).out = (c.row i').out → i = i'
  splitDiff : c.isSum = false → ∀ i ∈ c.keys, ∀ i' ∈ c.keys,
    Set.range (c.row i).leaf = Set.range (c.row i').leaf → i = i'

/-- Formal charge word at a vertex. -/
abbrev Word := Addr →₀ ℤ

export Finsupp (single)

def mass (w : Word) : ℕ := w.sum fun _ n => n.natAbs

def eval {E : Type*} [AddCommGroup E] (f : Addr → E) (w : Word) : E :=
  w.sum fun a n => n • f a

def Row.leaves (r : Row) : Word :=
  ∑ j, single (r.leaf j) (sign j)

def Row.rel (r : Row) : Word := r.leaves - single r.out 1

def Row.first (r : Row) : Addr :=
  if h : 0 < r.n then r.leaf ⟨0, h⟩ else default

namespace Recipe
variable (c : Recipe)

def pivot (i : Addr) : Addr :=
  if c.isSum then (c.row i).first else (c.row i).out

def coeff (w : Word) (i : Addr) : ℤ :=
  if c.isSum then w (c.row i).first else -w (c.row i).out

/-- Canonical representative modulo row relations:
eliminate first leaf for sum, output for split. -/
def proj (w : Word) : Word :=
  w - ∑ i ∈ c.keys, c.coeff w i • (c.row i).rel

/-- Word not equivalent to a single-slot harmonic. Zero is counted
as a harmonic. -/
def Mixed (w : Word) : Prop :=
  ∀ a n, c.proj w ≠ c.proj (single a n)

/-- Membership modulo resonance in the integer span of two ports. -/
def InPair (a b : Addr) (w : Word) : Prop :=
  ∃ m n, c.proj w = c.proj (single a m + single b n)

end Recipe

end Far
end

section
namespace Board

variable (b : Board)

/-- At gates the slots are (local) port labels; at print vertices
we can identify the slot with the source gate by print uniqueness. -/
def slot : Vertex → Port → Addr
  | .gate g, p => (b.localPort g p).label
  | .print _, p => p.gate

def slots : Vertex → Finset Addr
  | .gate g => (b.node g).ins ∪ (b.node g).outs
  | .print i => by
    classical
    exact b.gates.filter fun g => ∃ a, b.Prints ⟨g, a⟩ i

/-- Slot → track. -/
def ofSlot (v : Vertex) (a : Addr) : Port :=
  Classical.epsilon fun p => b.AtVertex v p ∧ b.slot v p = a

end Board
end

namespace Far

/-- Resonance recipes indexed by gate. -/
abbrev Book := Addr → Recipe

def Book.recipe (C : Book) : Vertex → Recipe
  | .gate g => C g
  | .print _ => Recipe.empty

structure Book.WF (C : Book) (b : Board) : Prop extends Board.WF b where
  noLoop : b.NoLoop
  gate : ∀ g ∈ b.gates, (C g).WF (b.node g).ins (b.node g).outs

/-- Carrier charges. Valid ones:
* `lf`: low;
* `harm p n`: track and nonzero coefficient;
* `mixed v w`: vertex and mixed word in canonical form. -/
inductive Charge where
  | lf
  | harm (p : Port) (n : ℤ)
  | mixed (v : Vertex) (w : Word)
deriving DecidableEq, Inhabited

namespace Charge

def flip : Charge → Charge
  | lf => lf
  | harm p n => harm p (-n)
  | mixed v w => mixed v (-w)

def length : Charge → ℕ
  | lf => 0
  | harm _ n => n.natAbs
  | mixed _ w => mass w

def harmonic (p : Port) (n : ℤ) : Charge :=
  if n = 0 then lf else harm p n

variable (b : Board) (C : Book)

/-- Algebraic validity (ignoring word length). -/
def Valid : Charge → Prop
  | lf => True
  | harm p n => b.HasOut p ∧ n ≠ 0
  | mixed v w => b.HasVertex v ∧ w.support ⊆ b.slots v ∧
    (C.recipe v).proj w = w ∧ (C.recipe v).Mixed w

def AtVertex (v : Vertex) : Charge → Prop
  | lf => True
  | harm p _ => b.AtVertex v p
  | mixed v' _ => v' = v

/-- Charge as a word at a vertex (possibly noncanonical). -/
def word (v : Vertex) : Charge → Word
  | lf => 0
  | harm p n => single (b.slot v p) n
  | mixed _ w => w

/-- Charge corresponding to a word at a vertex. -/
def ofWord (v : Vertex) (w : Word) : Charge :=
  Classical.epsilon fun q : Charge =>
    q.Valid b C ∧ q.AtVertex b v ∧
    (C.recipe v).proj (q.word b v) = (C.recipe v).proj w

end Charge
end Far

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
