module

public import OAI.Geometry.PlaneColoring.Book.AtlasProof.Data

/-!
Finite checks for ray injectivity and bar incidence.

* The table of bars passes the finite local checks and is strictly sorted.
* For completeness, we have short lists covering all orientations for each
  pipe. Counting list entries for all directed edges of all squares gives
  exactly the number of bars. Each bar supplies an entry, and sorting shows
  we don't count an entry twice.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
open SIMD

/-- Arbitrary sort key on rays. -/
def rayKey (y : Ray) : BitVec 35 := y.sp ++ y.d ++ y.q0 ++ y.q1

/-- Bar sort key: depends only on square index, edge, orientation. -/
def barKey (b : Bar) : BitVec 33 :=
  (b.sq ++ b.i ++ BitVec.ofBool b.j) ++
    (BitVec.ofBool b.o.r ++ (b.o.g ^^^ 1))

def count (p : Q) : Nat := (countTable.row p.toNat).toNat

def offer (p : Q) (k : Nat) : Orient :=
  offerTable.row (p ++ BitVec.ofNat 3 k).toNat

def offers (p : Q) (o : Orient) (k : Nat) : Prop :=
  Fits p o → k < count p ∧ offer p k = o

def sizeAt (sq : Square) (i : Ix) (j : Bool) : Nat :=
  if (sq.corner i).reached then count ((sq.corner i).pipe j) else 0

def tallyCorner (sq : Square) (i : Ix) : Nat :=
  sizeAt sq i false + sizeAt sq i true

def tally (sq : Square) : Nat :=
  (tallyCorner sq 0 + tallyCorner sq 1) + (tallyCorner sq 2 + tallyCorner sq 3)

def cumulative (i : Nat) : Nat := (prefixTable.row i).toNat

/-- Like `Square.barFar`, using only the fields required for orientation
change between endpoints. -/
def orientFar (sp : Spine) (g h : GI) (o : Orient) : Orient :=
  let here := (sp.g o.r).comp (o.g.comp g.inv)
  ⟨!o.r, (sp.g (!o.r)).inv.comp (here.comp h)⟩

/-- Like `Square.bar`, with two values supplied rather than recomputing. -/
def rayOf (sq : Square) (i : Ix) (j : Bool) (o : Orient)
    (sp : Spine) (far : Orient) : Ray :=
  let d := o.g.gap (sq.barGap i j)
  let q := sq.barQ i j o
  let q' := sq.barQ (otherIx i j) j far
  if o.r then ⟨sp, d.opp, q', q⟩ else ⟨sp, d, q, q'⟩

def fareId (t : BarId) : Nat := (fareIds.row t.toNat).toNat
def fare (t : BarId) : Fare := fares.row (fareId t)
def ordinal (t : BarId) : Nat := (fare t).ord.toNat

structure IncidenceChecks : Prop where
  rays : ∀ i : Nat, i < base.nr.toNat - 1 →
    rayKey (base.ray (BitVec.ofNat 18 i)) <
      rayKey (base.ray (BitVec.ofNat 18 (i+1)))
  orientations : ∀ (p : Q) (k : SymId),
    let g := sym p.ty k
    let ord := ordTable.row (p ++ k).toNat
    offers p ⟨false,g⟩ ord.1.toNat ∧ offers p ⟨true,g⟩ ord.2.toNat
  costs : ∀ i : Nat, i < base.ns.toNat →
    cumulative i + tally (base.square (BitVec.ofNat 18 i)) = cumulative (i+1) ∧
    (i = 0 → cumulative i = 0) ∧ (i+1 = base.ns.toNat → cumulative (i+1) = base.nb.toNat)
  links : ∀ k : Nat, k < fares.size →
    let f := fares.row k
    Fits f.p f.near ∧
    f.sp = f.p.sp ∧
    f.far = orientFar f.sp f.nearG f.farG f.near ∧
    f.ord.toNat < count f.p ∧ offer f.p f.ord.toNat = f.near
  bars : ∀ i : Nat, i < base.nb.toNat →
    let t := BitVec.ofNat 20 i
    let b := base.bar t
    let f := fare t
    let sq := base.square b.sq
    let x := sq.corner b.i
    (i + 1 < base.nb.toNat → barKey b < barKey (base.bar (BitVec.ofNat 20 (i+1)))) ∧
    b.sq.ult base.ns ∧ b.y.ult base.nr ∧
    fareId t < fares.size ∧ x.reached ∧
    f.p = x.pipe b.j ∧ f.nearG = x.g ∧
    f.farG = (sq.corner (otherIx b.i b.j)).g ∧ f.near = b.o ∧ f.far = b.far ∧
    base.ray b.y = rayOf sq b.i b.j b.o f.sp b.far

end OAI.Geometry.PlaneColoring.Book.AtlasProof
