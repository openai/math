module
public meta import OAI.NumberTheory.BSD.RADCOM.Chase.Facts
public meta import Std.Data.HashMap.Basic

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase

/-- Table identifier. 0 reserved for equations. -/
abbrev Tab := Nat

/-- A table stores either single facts or pairs. -/
inductive Desc where
  | single (p : Pred)
  | pair (p q : Pred)
  deriving Inhabited

structure Row where
  /-- Key to eliminate on. Always a fixed linear combination of the payload fields.
  - Singles: input (fact `x`).
  - Pairs: second input minus one coordinate in the first fact.
  -/
  key : Vec
  a : Fact
  /-- Only used for pairs. -/
  b : Fact
  deriving Inhabited

namespace Row

@[inline] def single (a : Fact) : Row := ⟨a.x, a, default⟩

def neutral (c : Ctx) (d : Desc) (e : Fact) : Row :=
  match d with
  | .single p => single (.neutral c p e)
  | .pair p q => ⟨e.x, .zfact c p, .neutral c q e⟩

def mix (c : Ctx) (d : Desc) (a : Row) (k : Int) (b : Row) : Row :=
  match d with
  | .single p => single (.mix c p a.a k b.a)
  | .pair p q =>
    ⟨.axpy c a.key k b.key, .mix c p a.a k b.a, .mix c q a.b k b.b⟩

def coeffOK (d : Desc) (r : Row) : Bool :=
  r.a.x.coeffOK && r.a.y.coeffOK &&
    (!(d matches .pair ..) || r.b.x.coeffOK && r.b.y.coeffOK)

end Row

/-- All pivots at a given generator index. -/
structure Column where
  shared : Option Fact := none
  own : Std.HashMap Tab Row := {}
  deriving Inhabited

structure Matrix where
  cols : Array Column := #[]
  deriving Inhabited

namespace Matrix

/-- Call when creating a generator. -/
@[inline] def extend (m : Matrix) : Matrix := ⟨m.cols.push {}⟩

@[inline] def size (m : Matrix) : Nat := m.cols.size

@[inline] private def update (m : Matrix) (i : Nat) (g : Column → Column) : Matrix :=
  ⟨m.cols.modify i g⟩

@[inline] private def put (m : Matrix) (t : Tab) (i : Nat) (r : Row) : Matrix :=
  m.update i fun col =>
    if t == 0 then { col with shared := some r.a }
    else { col with own := col.own.insert t r }

private def pivot? (c : Ctx) (m : Matrix) (t : Tab) (d : Desc) (i : Nat) : Option Row :=
  let col := m.cols[i]!
  if t == 0 then col.shared.map .single
  else match col.own[t]? with
  | some r => some r
  | none => col.shared.map (.neutral c d)

/-- Given single table, find row with indicated key. -/
partial def lookup (c : Ctx) (m : Matrix) (t : Tab) (p : Pred) (key : Vec) : Option Fact :=
  match key with
  | .nil => some (.zfact c p)
  | .cons g a _ _ =>
    match m.pivot? c t (.single p) g.idx with
    | none => none
    | some r =>
      let b := r.key.lead
      let k := a / b
      if a != k*b then none
      else
        let rem := Vec.axpy c key (-k) r.key
        (lookup c m t p rem).map fun f => .mix c p f k r.a

/-- Key is in span (only used on nonzero tables). -/
partial def contains (c : Ctx) (m : Matrix) (t : Tab) (key : Vec) : Bool :=
  match key with
  | .nil => true
  | .cons g a _ _ =>
    let col := m.cols[g.idx]!
    let r := match col.own[t]? with
      | some r => some r.key
      | none => col.shared.map Fact.x
    match r with
    | none => false
    | some v =>
      let k := a / v.lead
      a == k*v.lead && contains c m t (Vec.axpy c key (-k) v)

/-- Changes in one table. -/
private structure Changes where
  /-- Changed pivot indices, in strictly increasing order. -/
  indices : List Nat
  /-- Syzygy produced at the end, if any. -/
  residual : Option Row
  deriving Inhabited

@[inline] private def changedAt (i : Nat) (xs : List Nat) : List Nat :=
  match xs with
  | [] => [i]
  | j::_ => if i == j then xs else i :: xs

/--
Classic incremental echelon insertion. Pivots needn't be reduced or sign-normalized.
Error to caller on large coefficients.
-/
private partial def addRow (c : Ctx) (t : Tab) (d : Desc) (m : Matrix)
    (r : Row) (changes : List Nat := []) : Except String (Changes × Matrix) :=
  if !r.coeffOK d then .error "large chase coefficients"
  else match r.key with
  | .nil =>
    let trivial := r.a.zero && (!(d matches .pair ..) || r.b.zero)
    .ok (⟨changes, if trivial then none else some r⟩, m)
  | .cons g a _ _ =>
    let i := g.idx
    match m.pivot? c t d i with
    | none => .ok (⟨changedAt i changes, none⟩, m.put t i r)
    | some p =>
      let b := p.key.lead
      if a.natAbs < b.natAbs then
        addRow c t d (m.put t i r) (.mix c d p (-(b/a)) r) (changedAt i changes)
      else
        addRow c t d m (.mix c d r (-(a/b)) p) changes

/-- Insert row in nonzero table. Returns whether key was novel; also any syzygy. -/
def add (c : Ctx) (t : Tab) (d : Desc) (m : Matrix) (r : Row) :
    Except String (Bool × Option Row × Matrix) := do
  let (changes, m') ← addRow c t d m r
  return (!changes.indices.isEmpty, changes.residual, m')

/-- The shared pivot has changed at `i`; if a table has an overriding local
pivot there, ensure the neutral row for the new pivot is included too.
Remove the local pivot when the neutral one is as good or better, avoiding
keeping overrides in the common case (coefficients ±1). -/
private def wake (c : Ctx) (getDesc : Tab → Desc) (i : Nat) (m : Matrix)
    (out : Array (Tab × Row)) :
    Except String (Array (Tab × Row) × Matrix) := do
  let some p := m.cols[i]!.shared | throw "missing chase pivot"
  let rows := m.cols[i]!.own.toArray
  let mut m := m
  let mut out := out
  for (t, r) in rows do
    let d := getDesc t
    let neutralBetter := p.x.lead.natAbs ≤ r.key.lead.natAbs
    if neutralBetter then
      m := m.update i fun col => { col with own := col.own.erase t }
    let (changes, m') ← addRow c t d m (if neutralBetter then r else .neutral c d p)
    m := m'
    if let some w := changes.residual then
      out := out.push (t, w)
  return (out, m)

/-- Insert equation. Returns whether novel; also any syzygies in other tables. -/
def addEq (c : Ctx) (getDesc : Tab → Desc) (m : Matrix) (e : Fact) :
    Except String (Bool × Array (Tab × Row) × Matrix) := do
  let (changes, m) ← addRow c 0 (.single .eqn) m (.single e)
  let mut m := m
  let mut out := #[]
  for i in changes.indices do
    let (out', m') ← wake c getDesc i m out
    m := m'
    out := out'
  return (!changes.indices.isEmpty, out, m)

end Matrix
end OAI.NumberTheory.BSD.RADCOM.Chase
