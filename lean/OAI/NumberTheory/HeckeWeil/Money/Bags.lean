module
public import OAI.NumberTheory.HeckeWeil.Money.Bridge

/-!
# Bags

The idea of a bag is a (signed, scaled) sum of terms with a (possibly
conditional) nonnegativity constraint from value-space linear reasoning.
If this constraint applies, positive contributions (credits) must
compensate for negative contributions (debts).

Bags are just a heuristic for finding relevant bridge violations.
For instance if, in such a bag, log prices say that a single debt
dwarfs all the credits, look for a violated bridge comparing this debt
to one of the credits. Bags are computed by approximate projection: we
allow combinations even of conditionally active rows, and retain only
approximate coefficients; not checking the constraint itself, just using
bag structure to guide violation search.
-/

public meta section
namespace OAI.NumberTheory.HeckeWeil.Money.Bags
open Bridge

def negate (v : Vec) : Vec := v.map fun (i, q) => (i, -q)

/-- Flatten some sum terms (that aren't ports), preparatory to projection. -/
def flat (w : World) : Array Vec := Id.run do
  let mut out := Array.emptyWithCapacity w.arena.terms.size
  for i in [:w.arena.terms.size] do
    let v := [(i, 1)]
    let v :=
      if !(w.seen.testBit i) || w.links.contains i then v
      else
        match w.arena.op i with
        | .neg x => negate out[x]!
        | .add x y =>
          if out[x]!.length + out[y]!.length ≤ 256 then Simplex.axpy out[x]! 1 out[y]!
          else v
        | _ => v
    out := out.push v
  return out

/-- Projection bucket for one non-port pivot; positive/negative coefficient rows. -/
structure Bucket where
  pos : Array (Rat × Vec) := #[]
  neg : Array (Rat × Vec) := #[]
  deriving Inhabited

def Bucket.add (b : Bucket) (q : Rat) (v : Vec) : Bucket :=
  if q < 0 then { b with neg := b.neg.push (q, v) }
  else { b with pos := b.pos.push (q, v) }

structure FM where
  seen : Std.HashSet Vec := {}
  out : Array Vec := #[]
  queue : Array Bucket
  fuel : Nat := 1000

def small (q : Rat) : Bool := q.num.natAbs.log2 ≤ 2048 && q.den.log2 ≤ 2048

def add (w : World) (f : FM) (v : Vec) : FM := Id.run do
  let (_, p) :: _ := v | return f
  if v.length > 300 || !(v.all (small ·.2)) then return f
  let v := if p == 1 || p == -1 then v else Simplex.axpy [] (if p > 0 then p⁻¹ else -p⁻¹) v
  if f.seen.contains v then return f
  let f := { f with seen := f.seen.insert v }
  if let some (i, q) := v.find? (fun (i, _) => !w.links.contains i) then
    return { f with queue := f.queue.modify i (·.add q v) }
  else if v.length >= 2 then
    return { f with out := f.out.push v }
  else return f

def process (w : World) (f : FM) (b : Bucket) (cap : Nat := 40) : FM := Id.run do
  let mut n := min cap f.fuel
  let mut f := f
  for (p, v) in b.pos do
    for (q, u) in b.neg do
      if n == 0 then return f
      f := add w { f with fuel := f.fuel - 1 } (Simplex.axpy v (-p / q) u)
      n := n - 1
  return f

/-- A capped Fourier-Motzkin projection onto sums of ports. -/
def project (w : World) (rows : Array Fact) : FM := Id.run do
  let flat := flat w
  let mut f := { queue := Array.replicate w.arena.terms.size {} : FM }
  for row in rows do
    let v := row.vec.foldl (fun v (i, p) =>
      if p == 0 then v else Simplex.axpy v p flat[i]!) []
    f := add w f v
    if row.rel == .eq then f := add w f (negate v)
  for j in [:w.arena.terms.size] do
    let b := f.queue[f.queue.size - 1 - j]!
    f := process w f b
  return f

/-- Extra round also pivoting on port terms. -/
def extra (w : World) (f : FM) : Array Vec := Id.run do
  let mut bs : Array Bucket := .replicate w.arena.terms.size {}
  for v in f.out do
    for (i, p) in v do
      bs := bs.modify i (·.add p v)
  let mut f := { f with out := #[], fuel := 300 }
  for j in [:bs.size] do
    let i := bs.size - 1 - j
    let b := bs[i]!
    if b.neg.size * b.pos.size > 48 then continue
    f := process w f b 24
  return f.out

structure Entry where
  id : Nat
  neg : Bool
  /-- approximate log2 of absolute coefficient -/
  k : Int
  /-- Absolute coefficient is a power of 2. -/
  dyadic : Bool
  deriving Inhabited

abbrev Bag := Array Entry

def bag (v : Vec) : Bag :=
  v.toArray.map fun (i, q) =>
    let n := q.num.natAbs
    let dy := (n &&& (n - 1)) == 0 && (q.den &&& (q.den - 1)) == 0
    ⟨i, q < 0, (n.log2 : Int) - q.den.log2, dy⟩

def bank (vs : Array Vec) := vs.map bag

/-- Credit or debt entries, with top approximate log price and maximizer. -/
structure Side where
  top : Entry
  score : Rat
  rest : List Entry := []
  deriving Inhabited

def side (old : Option Side) (e : Entry) (q : Rat) : Option Side :=
  match old with
  | none => some ⟨e, q, []⟩
  | some s =>
    if q > s.score then some ⟨e, q, s.top :: s.rest⟩
    else some { s with rest := e :: s.rest }

/-- Nonzero entries partitioned into debts and credits, if both nonempty. -/
def sides (s : Sample) (b : Bag) : Option (Side × Side) := do
  let mut d := none
  let mut c := none
  for e in b do
    let p := s.pts[e.id]!
    if p.a == 0 then continue
    let q := if e.k == 0 then p.b else p.b + e.k
    if e.neg != p.neg then d := side d e q
    else c := side c e q
  return (← d, ← c)

/-- Look for a violation: could `c` pay `d`, possibly after
a slack factor `2 ^ slack`? Try to account for the coefficients. -/
def charge (s : Sample) (d c : Entry) (slack : Int) : Option Violation :=
  let k := c.k - d.k
  let x := s.pts[d.id]!
  let y := s.pts[c.id]!
  let cap : Int := 1024
  let lo := min cap (max (-cap) k)
  let hi := min cap (lo + slack)
  if d.dyadic && c.dyadic then
    if slack == 0 then check x y lo
    else around x y hi lo hi
  else around x y (hi + 1) (lo - 1) (hi + 2)

/-- Target a debt at least as large in approximate log price as every credit. -/
def tropical (s : Sample) (b : Bag) : Option Violation := do
  let (d, c) ← sides s b
  if d.score < c.score then return ← none
  -- Allow a factor covering the possible number of credits.
  let slack := if b.size <= 2 then 0 else 1 + (b.size - 2).log2
  if let some v := charge s d.top c.top slack then return v
  c.rest.findSome? (charge s d.top · slack)

-- relaxed bag-guided comparisons as fallback
def nearby (s : Sample) (b : Bag) : Option Violation := do
  let (d, c) ← sides s b
  let attempt := fun (x y : Entry) =>
    let k := y.k - x.k
    if k.natAbs > 512 then none
    else around s.pts[x.id]! s.pts[y.id]! k (k - 3) (k + 4)
  if b.size <= 2 then return ← none
  attempt d.top c.top <|>
    c.rest.findSome? (attempt d.top) <|>
    d.rest.findSome? (attempt · c.top)

end OAI.NumberTheory.HeckeWeil.Money.Bags
