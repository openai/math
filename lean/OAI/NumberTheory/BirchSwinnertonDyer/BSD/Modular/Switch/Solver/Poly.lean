module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Rules

/-!
# Tactic internals: sparse polynomials
-/

public meta section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Lean Meta

namespace BSD.Modular.Switch.Solver

/- Exponents packed in base 2^16; we only use modest degrees/memory sizes.
For this tactic and its applications we only target small systems.
Soundness does not depend on the computations here. -/

structure P where
  terms : List (Nat × Int)
  deriving Inhabited, BEq, Repr

namespace P

def exponent (m i : Nat) : Nat := (m >>> (16*i)) &&& 65535
def factor (i d : Nat) : Nat := d <<< (16*i)
def vTop (m : Nat) : Nat := m.log2 / 16

partial def divides (a b : Nat) : Bool :=
  a == 0 || ((a &&& 65535) ≤ (b &&& 65535) && divides (a >>> 16) (b >>> 16))

partial def infimum (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0
  else (infimum (a >>> 16) (b >>> 16) <<< 16) + min (a &&& 65535) (b &&& 65535)

partial def supremum (a b : Nat) : Nat :=
  if a == 0 then b else if b == 0 then a
  else (supremum (a >>> 16) (b >>> 16) <<< 16) + max (a &&& 65535) (b &&& 65535)

partial def degrees (m : Nat) : List (Nat × Nat) :=
  if m == 0 then []
  else
    let i := vTop m
    let d := exponent m i
    (i,d) :: degrees (m - factor i d)

def mon (m : Nat) (c : Int) : P :=
  if c == 0 then ⟨[]⟩ else ⟨[(m,c)]⟩

def num (c : Int) : P := mon 0 c
def xp (i d : Nat) : P := mon (factor i d) 1
def x (i : Nat) : P := xp i 1

instance (n : Nat) : OfNat P n := ⟨num n⟩

def size (p : P) : Nat := p.terms.length

def lead (p : P) : Nat × Int := p.terms.headD (0,0)
def key (p : P) : Nat := p.lead.1
def top (p : P) : Nat := vTop p.key
def deg (p : P) : Nat := exponent p.key p.top

def degAt (p : P) (i : Nat) : Nat :=
  if i == p.top then p.deg
  else if i > p.top then 0
  else p.terms.foldl (fun a t => max a (exponent t.1 i)) 0

def cap (p : P) : Nat :=
  p.terms.foldl (fun a t => supremum a t.1) 0

def commonMon (p : P) : Nat :=
  p.terms.foldl (fun a t => infimum a t.1) p.key

def content (p : P) : Int :=
  let g := p.terms.foldl (fun a t => if a == 1 then 1 else Nat.gcd a t.2.natAbs) 0
  if p.lead.2 < 0 then -(g : Int) else g

def divNum (p : P) (c : Int) : P :=
  if c == 1 then p else ⟨p.terms.map fun (m,d) => (m,d/c)⟩

def prim (p : P) : P := p.divNum p.content

def coeff (p : P) (i d : Nat) : P :=
  ⟨p.terms.filterMap fun (m,c) =>
    if exponent m i == d then some (m - factor i d,c) else none⟩

def lc (p : P) : P := p.coeff p.top p.deg

def coeffs (p : P) : List (Nat × P) :=
  go p.top p.terms 0 [] []
where
  go (i : Nat) (ts : List (Nat × Int)) (d : Nat) (chunk : List (Nat × Int))
      (acc : List (Nat × P)) : List (Nat × P) :=
    let emit (_ : Unit) := if chunk.isEmpty then acc else (d,⟨chunk.reverse⟩) :: acc
    match ts with
    | [] => emit ()
    | (m,c) :: ts' =>
      let e := exponent m i
      let t := (m-factor i e,c)
      if d == e then go i ts' d (t::chunk) acc
      else go i ts' e [t] (emit ())

partial def addCore (as bs acc : List (Nat × Int)) : List (Nat × Int) :=
  match as, bs with
  | [], _ => acc.reverseAux bs
  | _, [] => acc.reverseAux as
  | a::as', b::bs' =>
    if a.1 == b.1 then
      let c := a.2 + b.2
      addCore as' bs' (if c == 0 then acc else (a.1,c)::acc)
    else if a.1 > b.1 then addCore as' bs (a::acc)
    else addCore as bs' (b::acc)

instance : Add P := ⟨fun a b => ⟨addCore a.terms b.terms []⟩⟩
instance : Neg P := ⟨fun a => ⟨a.terms.map fun (m,c) => (m,-c)⟩⟩
instance : Sub P := ⟨fun a b => a + -b⟩

partial def combine {α : Type} [Inhabited α] (f : α → α → α) (emp : α) (as : List α) : α :=
  match as with
  | [] => emp
  | [a] => a
  | _ => combine f emp (step as [])
where
  step (xs acc : List α) : List α :=
    match xs with
    | a::b::xs => step xs (f a b :: acc)
    | _ => acc.reverseAux xs

def shiftMul (p : P) (m : Nat) (c : Int) : P :=
  if c == 0 then 0 else ⟨p.terms.map fun (n,d) => (m+n,c*d)⟩

def mul (p q : P) : P :=
  if p == 1 then q
  else if q == 1 then p
  else
    let (a,b) := if p.size < q.size then (p,q) else (q,p)
    combine (·+·) 0 (a.terms.map fun (m,c) => b.shiftMul m c)

instance : Mul P := ⟨mul⟩

/-- exact division or `none`; with a term limit for the quotient -/
partial def exact? (p q : P) (limit : Nat := 2048) : Option P := do
  if p == 0 then return 0
  if q == 0 then return ← none
  if q == 1 then return p
  if p == q then return 1
  let (m,c) := q.lead
  unless p.key ≥ m && divides m p.key && p.lead.2 % c == 0 do return ← none
  if q.size == 1 then
    unless p.terms.all (fun (n,d) => divides m n && d%c == 0) do return ← none
    return ⟨p.terms.map fun (n,d) => (n-m,d/c)⟩
  let capP := p.cap
  let capQ := q.cap
  unless divides capQ capP do return ← none
  go m c (capP-capQ) limit p []
where
  go (m : Nat) (c : Int) (capQnt fuel : Nat) (r : P) (acc : List (Nat × Int)) : Option P :=
    if r == 0 then some ⟨acc.reverse⟩
    else
      let (n,d) := r.lead
      if fuel != 0 && divides m n && d % c == 0 && divides (n-m) capQnt then
        let u := n-m
        let b := d/c
        go m c capQnt (fuel-1) (r + q.shiftMul u (-b)) ((u,b)::acc)
      else none

def bits (p : P) : Nat :=
  p.terms.foldl (fun b t => max b (t.2.natAbs.log2 + 1)) 0

def simpleGcd (p q : P) : P :=
  mon (infimum p.commonMon q.commonMon) (Nat.gcd p.content.natAbs q.content.natAbs)

def specialize (p : P) (i : Nat) (x : Int) : P :=
  if p.top != i then p
  else combine (·+·) 0 (p.coeffs.map fun (d,c) => c.shiftMul 0 (x^d))

partial def interpolate (p : P) (i d : Nat) (x : Int) : Option P :=
  go p d 0 []
where
  go (r : P) (k e : Nat) (acc : List (Nat × Int)) : Option P :=
    if k > 4096 || acc.length > 2048 then none
    else if r == 0 then some ⟨acc⟩
    else
      let s : P := ⟨r.terms.filterMap fun (m,c) =>
        let q := (c+x/2)/x
        if q == 0 then none else some (m,q)⟩
      let coeff := r + s.shiftMul 0 (-x)
      let acc := (coeff.shiftMul (factor i e) 1).terms ++ acc
      if k == 0 then
        if s == 0 then some ⟨acc⟩ else none
      else go s (k-1) (e+1) acc

/-- Heuristic gcd, by specializing variables and lifting by balanced digits.
Only used as a guess for simplification. -/
partial def guess? (p q : P) : Option P := do
  if p == 0 || q == 0 then return ← none
  if p.size ≤ 1 || q.size ≤ 1 then return simpleGcd p q
  let i := max p.top q.top
  let b := max p.bits q.bits + 24
  if b * (max (p.degAt i) (q.degAt i) + 2) > 524288 then return ← none
  let x : Int := ((1 <<< b : Nat) : Int) - (2*i + 111333)
  let s ← guess? (p.specialize i x) (q.specialize i x)
  let g ← s.interpolate i (min (p.degAt i) (q.degAt i)) x
  return g.prim.shiftMul 0 (Nat.gcd p.content.natAbs q.content.natAbs)

/-- Try for a nontrivial common factor; return it and the two cofactors. -/
def common? (p q : P) : Option (P × P × P) :=
  if p == 0 || q == 0 then none
  else (guess? p q).bind verify <|> verify (simpleGcd p q)
where
  verify (g : P) := do
    guard (g != 1)
    return (g,← p.exact? g,← q.exact? g)

def toBriefString (p : P) : String :=
  if p == 0 then "0"
  else String.intercalate " " (p.terms.take 30 |>.map term) ++
    if p.size > 30 then " ..." else ""
where
  term (t : Nat × Int) : String :=
    let s := if t.2 < 0 then "-" else "+"
    let c := t.2.natAbs
    let b := if c == 1 && t.1 != 0 then "" else if c.log2 > 100 then "C" else toString c
    s ++ b ++ String.join ((degrees t.1).map fun (i,d) =>
      if d == 1 then s!"v{i}" else s!"v{i}^{d}")

def check (p : P) : MetaM Unit := do
  Core.checkSystem "splash"
  if p.size > 2048 || p.bits > 32768 ||
      (degrees p.cap).any (fun t => t.2 > 8192) then
    throwError "splash: polynomial too large ({p.size} terms, {p.bits} bits): {p.toBriefString}"

def mulSafe (p q : P) : MetaM P := do
  if p.size * q.size > 131072 then
    throwError "splash: large multiplication ({p.size} × {q.size} terms)"
  let r := p * q
  r.check
  return r

partial def powSafe (p : P) (n : Nat) : MetaM P := do
  if n == 0 then return 1
  if n == 1 then return p
  let t ← p.powSafe (n/2)
  let r ← t.mulSafe t
  if n % 2 == 1 then r.mulSafe p else return r

end P

/-! Rough safety check to keep integer sizes in kernel reduction reasonable. -/

namespace Heat

inductive Op where
| lit (n : Nat)
| x (i : Nat)
| max (a b : Nat)
| add (a b : Nat)
| pow (a n : Nat)

structure State where
  ops : Array Op := #[]
  seen : Std.HashMap Expr Nat := {}
  arity : Nat := 0

partial def plan (e : Expr) : StateT State MetaM Nat := do
  if let some i := (← get).seen[e]? then return i
  if e.isAppOf ``C.neg then
    let i ← plan e.appArg!
    modify fun s => { s with seen := s.seen.insert e i }
    return i
  let op ←
    if e.isAppOf ``C.add then
      pure <| Op.max (← plan e.appFn!.appArg!) (← plan e.appArg!)
    else if e.isAppOf ``C.mul then
      pure <| Op.add (← plan e.appFn!.appArg!) (← plan e.appArg!)
    else
      unless e.isAppOf ``C.nat || e.isAppOf ``C.x || e.isAppOfArity ``C.pow 2 do
        throwError "splash: unexpected code"
      let some n := e.appArg!.rawNatLit? |
        throwError "splash: unexpected code"
      if e.isAppOf ``C.nat then pure <| .lit (if n ≤ 1 then 0 else (n-1).log2+1)
      else if e.isAppOf ``C.x then
        modify fun s => { s with arity := max s.arity (n+1) }
        pure <| .x n
      else pure <| .pow (← plan e.appFn!.appArg!) n
  let i := (← get).ops.size
  modify fun s => { s with ops := s.ops.push op, seen := s.seen.insert e i }
  return i

structure Cost where
  tests : Nat := 0
  ops : Nat := 0
  peak : Nat := 0
  total : Nat := 0
  deriving Repr

def charge (c : Cost) (s : State) (last : Nat) : Cost := Id.run do
  let mut vars : Array Nat := #[]
  let mut peak := c.peak
  let mut total := c.total
  for _ in [:s.arity + 1] do
    let mut v : Array Nat := #[]
    for op in s.ops do
      let l := match op with
        | .lit n => n
        | .x i => vars[i]?.getD 0
        | .max a b => max v[a]! v[b]! + 1
        | .add a b => v[a]! + v[b]!
        | .pow a n => v[a]! * n
      peak := max peak l
      total := total + l
      v := v.push l
    vars := vars.push (v[last]! + 1)
  return { tests := c.tests+1, ops := c.ops+(s.arity+1)*s.ops.size, peak, total }

def check (proof : Expr) : MetaM Cost := do
  let go (e : Expr) : StateT Cost MetaM Unit := do
    if e.isAppOfArity ``Scene.same 4 then
      let p := e.appFn!.appFn!.appArg!
      let q := e.appFn!.appArg!
      let (i,s) ← (plan (mkApp2 (mkConst ``C.add) p q)).run {}
      modify (charge · s i)
  let (_,c) ← (proof.forEach go).run {}
  if c.peak > 2^23 || c.total > 2^30 then
    throwError "splash: high estimated cost {repr c}"
  return c

end Heat

end BSD.Modular.Switch.Solver

end OAI.NumberTheory.BirchSwinnertonDyer
