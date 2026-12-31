module
public import OAI.Geometry.PlaneColoring.Book.Data
public import OAI.Tactic.SIMD.Derive

/-!
# Book finite alphabets and records

The lookup functions use total bit-vector operations. Correctness lemmas in the semantic
interface characterize their values at valid indices.
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Book

/-- Group element index. Reflection in bit 0; higher bits lex permutation
rank. Identity = 0. -/
abbrev GI := BitVec 11

/-- Mask of colors 0,...,5. -/
abbrev Mask := BitVec 6

/-- Gap code 0..11. Even exact, odd open interval. -/
abbrev GapI := BitVec 4

/-- Node type: D,P,T,S are 0,1,2,3. -/
abbrev Ty := BitVec 2

/-- Pipe in standard coordinates. Type in high 2 bits, local index in low 10. -/
abbrev Q := BitVec 12

/-- Spine (active pipe orbit) index. -/
abbrev Spine := BitVec 7

namespace GapI

def valid (d : GapI) : Bool := d.ult 12

/-- Negation modulo 12 on valid inputs. -/
def flip (d : GapI) : GapI :=
  if d == 0 then 0 else 12 - d

/-- Shift by 6 modulo 12 on valid inputs. -/
def opp (d : GapI) : GapI :=
  if d.ult 6 then d + 6 else d - 6

/-- Addition modulo 12 on valid inputs. -/
def plus (d e : GapI) : GapI :=
  if d.ult (12 - e) then d + e else d - (12 - e)

end GapI

namespace Ty

def crown (t : Ty) : Bool := t.ult 2

def pal (t : Ty) : Mask :=
  if t == 1 then 31 else if t == 2 then 7 else 15

def count (t : Ty) : BitVec 10 :=
  if t == 0 then 564 else if t == 1 then 666 else if t == 2 then 513 else 705

def countOn (t : Ty) : BitVec 10 :=
  if t == 0 then 556 else if t == 1 then 655 else if t == 2 then 504 else 696

def next (t : Ty) (i j : BitVec 3) : Bool :=
  let last := if t == 0 then 3#3 else 4#3
  t.crown &&
    ((i.ult last && j == i + 1) || (i == last && j == 0))

def mark (t : Ty) : Mask := if t == 3 then 3 else 0

end Ty

noncomputable section

namespace Q

def ty (p : Q) : Ty := p.extractLsb' 10 2
def idx (p : Q) : BitVec 10 := p.extractLsb' 0 10

def valid (p : Q) : Bool := p.idx.ult p.ty.count
def on (p : Q) : Bool := p.idx.ult p.ty.countOn

def l (p : Q) : Mask := Data.l.row p.toNat
def r (p : Q) : Mask := Data.r.row p.toNat
def near (p : Q) : Mask := Data.near.row p.toNat
def hot (p : Q) : BitVec 2 := Data.hot.row p.toNat

/-- Reverse pipe in destination coordinates on active pipes. -/
def back (p : Q) : Q := Data.back.row p.toNat

/-- On active pipes, positive map from destination coordinates to our coordinates. -/
def g (p : Q) : GI := Data.nextG.row p.toNat

/-- Destination palette (source coordinates) on active pipes. -/
def pal (p : Q) : Mask := Data.pal.row p.toNat

/-- Spine number on active pipes. -/
def sp (p : Q) : Spine := Data.sp.row p.toNat

/-- Expand 10 token bits indexed 3,5,6,9,10,12,17,18,20,24. -/
def expandTokens (m : BitVec 10) : BitVec 64 :=
  0#39 ++ (
   (m.extractLsb' 9 1 ++ 0#3 ++ m.extractLsb' 8 1 ++ 0#1 ++ m.extractLsb' 6 2 ++ 0#4) ++
   (m.extractLsb' 5 1 ++ 0#1 ++ m.extractLsb' 3 2 ++ 0#2 ++
    m.extractLsb' 1 2 ++ 0#1 ++ m.extractLsb' 0 1 ++ 0#3))

/-- Bit indexed by mask: tokens received. -/
def recv (p : Q) : BitVec 64 := expandTokens (Data.recv.row p.toNat)

/-- Bit indexed by mask: tokens sent. -/
def spent (p : Q) : BitVec 64 := expandTokens (Data.spent.row p.toNat)

def letter (p : Q) (b : Bool) : Mask := if b then p.r else p.l

def heat (p : Q) (b : Bool) : Bool :=
  (if b then p.hot.extractLsb' 1 1 else p.hot.extractLsb' 0 1) == 1

end Q

namespace GI

def valid (g : GI) : Bool := g.ult 1440
def orient (g : GI) : BitVec 1 := g.extractLsb' 0 1
def rev (g : GI) : Bool := g.orient == 1
/-- Rank used for lookups. Invalid indices treated as the identity
permutation (but retaining their orientation bit). -/
def rank (g : GI) : BitVec 10 := if g.valid then g.extractLsb' 1 10 else 0

def gap (g : GI) (d : GapI) : GapI := if g.rev then d.flip else d
def color (g : GI) (m : Mask) : Mask := Data.color.row (g.rank ++ m).toNat
def inv (g : GI) : GI := Data.inv.row g.rank.toNat ++ g.orient

/-- Quotient and remainder by 24 of a permutation rank < 720. After
dropping the low 3 bits, divide by 3 via multiply by 85 = 5*17. -/
def factor (r : BitVec 10) : BitVec 5 × BitVec 5 :=
  let x := r.extractLsb' 3 7
  let a := x + 1
  let b := (a ++ 0#2) + (0#2 ++ a)
  let c := (b ++ 0#4) + (0#4 ++ b)
  let q := c.extractLsb' 8 5
  let m := x.extractLsb' 0 2 + q.extractLsb' 0 2
  (q, m ++ r.extractLsb' 0 3)

/-- Composition, rightmost applied first. Factor the left permutation
through the subgroup fixing 0 and 1, to use two small LUTs. -/
def comp (g h : GI) : GI :=
  let f := factor g.rank
  let j := Data.lo.row (h.rank ++ f.2).toNat
  Data.hi.row (j ++ f.1).toNat ++ (g.orient ^^^ h.orient)

def offset (g : GI) (t : Ty) : BitVec 12 := Data.offset.row (g ++ t).toNat

/-- Valid element stabilizing this standard signature. -/
def stab (g : GI) (t : Ty) : Bool := g.valid && !(g.offset t == 4095)

/-- Transform pipe index (for stabilizer elements). -/
def q (g : GI) (p : Q) : Q :=
  let i := (g.offset p.ty ++ 0#4) + (0#6 ++ p.idx)
  p.ty ++ Data.perm.row i.toNat

end GI

namespace Spine

def valid (s : Spine) : Bool := s.ult 90

def pivot (s : Spine) (r : Bool) : Q :=
  Data.pivot.row (BitVec.ofBool r ++ s).toNat

def ty (s : Spine) (r : Bool) : Ty := (s.pivot r).ty

/-- Positive map from side to spine coordinates. -/
def g (s : Spine) (r : Bool) : GI := if r then Data.spineG.row s.toNat else 0

end Spine

end

open SIMD

/-- A corner of a square record, if reached. Positive map g from
corner coordinates to square coordinates; pipes ordered axis 0, 1. -/
structure Corner where
  reached : Bool
  g : GI
  p : Q
  q : Q
deriving DecidableEq, Repr, Inhabited, Codec

/-- Square record. Gap d from first axis to second axis at corner 0.
Corner numbering: bit j set if far end along axis j. -/
structure Square where
  d : GapI
  c0 : Corner
  c1 : Corner
  c2 : Corner
  c3 : Corner
deriving DecidableEq, Repr, Inhabited, Codec

/-- Pipe pair at one node with gap d. -/
structure Pair where
  p : Q
  d : GapI
  q : Q
deriving DecidableEq, Repr, Inhabited, Codec

/-- Reading at both ends of a spine in one direction, d from side 0 pivot. -/
structure Ray where
  sp : Spine
  d : GapI
  q0 : Q
  q1 : Q
deriving DecidableEq, Repr, Inhabited, Codec

abbrev Ix := BitVec 2

def ixBit (i : Ix) (j : Bool) : Bool :=
  (if j then i.extractLsb' 1 1 else i.extractLsb' 0 1) == 1

def otherIx (i : Ix) (j : Bool) : Ix := i ^^^ (if j then 2 else 1)

def Corner.ty (c : Corner) : Ty := c.p.ty
def Corner.pipe (c : Corner) (j : Bool) : Q := if j then c.q else c.p

def Square.corner (s : Square) (i : Ix) : Corner :=
  if i == 0 then s.c0 else if i == 1 then s.c1 else if i == 2 then s.c2 else s.c3

def Square.gap (s : Square) (i : Ix) : GapI :=
  if i == 0 || i == 3 then s.d else s.d.opp

def Square.pair (s : Square) (i : Ix) : Pair :=
  ⟨(s.corner i).p, s.gap i, (s.corner i).q⟩

def Pair.swap (a : Pair) : Pair := ⟨a.q, a.d.flip, a.p⟩

noncomputable def Pair.turn (a : Pair) (g : GI) : Pair :=
  ⟨g.q a.p, g.gap a.d, g.q a.q⟩

def Ray.q (y : Ray) (r : Bool) : Q := if r then y.q1 else y.q0
def Ray.gap (y : Ray) (r : Bool) : GapI := if r then y.d.opp else y.d

end OAI.Geometry.PlaneColoring.Book
