module

public import OAI.Geometry.PlaneColoring.Pipes.ArrayPlan.ArrayLayout
public import OAI.Geometry.PlaneColoring.Pipes.Mux
public import OAI.Geometry.PlaneColoring.Pipes.Polish.ExclusionQueries
public import OAI.Geometry.PlaneColoring.Pipes.Ticket.Data
public import OAI.Geometry.PlaneColoring.Pipes.Tree

/-!
SAT problem for the tickets discarded by polish.

For each discarded ticket, pick a pair of pipes at one corner,
possibly using the same edge twice, possibly changing frame.
Optionally, include a third pipe one edge over. Exclude that pattern
(with its associated gap) via Wave.

All exclusions in this file use Wave.
-/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Polish
open Book FiniteModel Fan Tree

/-- Always reached (fall back to corner 0). -/
def idx (h : Hint) (s : Square) : Book.Ix :=
  if (s.corner h.corner).reached then h.corner else 0

def repeatOrNot (h : Hint) (p : Book.Pair) : Book.Pair :=
  if h.same then ⟨p.p, 0, p.p⟩ else p

def order (h : Hint) (p : Book.Pair) : Book.Pair :=
  repeatOrNot h (if h.first then p.swap else p)

def spin (h : Hint) (t : Ty) : GI :=
  if h.turn.stab t then h.turn else 0

/-- If triple, also read in the standard view obtained by
stepping across the first pipe. -/
structure Pattern extends Book.Pair where
  triple : Bool
  tail : Q
deriving SIMD.Codec

def augment (h : Hint) (p : Book.Pair) (into : GI) (c : Corner) : Pattern :=
  let delta := p.p.g.inv.comp (into.comp c.g)
  ⟨p, h.triple && !h.same && p.p.on && c.reached, delta.q (c.pipe (!h.first))⟩

def select (h : Hint) (s : Square) : Pattern :=
  let i := idx h s
  let c := s.corner i
  let g := spin h c.ty
  augment h ((order h (s.pair i)).turn g) (g.comp c.g.inv)
    (s.corner (otherIx i h.first))

def index (k : Row) : Ticket.Row :=
  Ticket.postN + k.setWidth 18

def target (k : Row) : Pattern :=
  select (hints.row k.toNat) (Ticket.read (index k)).square

structure PolishSig (s : Stage) extends Wire.WireSig s where
  /-- In frame g (taking local colors to mesh colors). -/
  seen : s.Slot → V → D → GI → Q → Prop

/-- Select a layer peg with zero, one or two color arguments. -/
structure Port where
  tag : BitVec 2
  side : Bool
  field : C
deriving SIMD.Codec

def Port.peg (r : Port) (a b : C) : Peg :=
  if r.tag = 0 then Layer.on
  else if r.tag = 1 then Layer.hot r.side
  else if r.tag = 2 then Layer.mono r.field a
  else Mux.binary r.side a b

variable {s : Stage}

structure Rules (x : PolishSig s) : Prop where
  wire : Wire.Rules x.toWireSig
  rigid_seen (v d g q) : s.Rigid fun i => x.seen i v d g q
  pin (v : V) (d : D) (g : GI) (q : Q) (f : Bool) (r : Port) (a b : C) (u : Bool) :
    Schema.Step s.lot v d → r.field < 5 → a < 6 → b < 6 →
    pin (leaf q) f (r.peg a b) u →
    s.All fun i => x.seen i v d g q →
      Mux.sign u (x.bit i
        (if f then v.step d else v)
        (if f then d.opp else d)
        (r.peg (Layer.pc g a) (Layer.pc g b)))

def Query (x : PolishSig s) : Prop :=
  s.Check 3640
    (fun k => ArrayPlan.lot true (target k).d)
    (fun k => (target k).d.setWidth 24)
    (fun _ => True)
    (fun k i =>
      let y := target k
      let d := ArrayPlan.axis true y.d
      ¬ x.seen i rootV 0 0 y.p ∨
      ¬ x.seen i rootV d 0 y.q ∨
      (y.triple ∧ ¬ x.seen i (rootV.step 0) d y.p.g y.tail))

end OAI.Geometry.PlaneColoring.Pipes.Polish
