module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Poly

/-!
# Sparse simplex oracle for `price`

Linear programming over the ordered field with giant variables (the slots).
Look for an impossible linear combination of constraints. Each constraint
is a polynomial (zero, nonnegative or positive). The simplex returns
multipliers that are integer polynomials in the slots, strictly positive
except on equality constraints (among the constraints used). Combined
we get a polynomial in slots that should be nonnegative but is strictly
negative, or zero when it should be strictly positive. During the search
we determine signs simply by leading coefficients.
Separations don't need to be infinite: the final certificate checks the
signs it needs (`Poly`).

No proof terms during the simplex. The external interface refers to the
index of the constraint in the tableau; a certificate only has to build
proofs for the constraints participating in the conflict.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public meta section

open Lean

/-! ## Sparse integer polynomials -/

/-- Monomial: (variable id, positive exponent) pairs, strictly decreasing id. -/
@[expose] def Mon := List (Nat × Nat) deriving BEq, Hashable, Inhabited

namespace Mon

def unit : Mon := []
def var (i : Nat) : Mon := [(i, 1)]
def isUnit : Mon → Bool := List.isEmpty

protected def cmp : Mon → Mon → Ordering
  | (i,d)::m, (j,e)::n =>
    if i == j then
      if d == e then Mon.cmp m n else compare d e
    else compare i j
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt

partial def mul (m n : Mon) : Mon :=
  match m, n with
  | [], _ => n
  | _, [] => m
  | ((i,d)::as), ((j,e)::bs) =>
    if i == j then (i,d+e)::mul as bs
    else if i < j then (j,e)::mul m bs
    else (i,d)::mul as n

partial def gcd (m n : Mon) : Mon :=
  match m, n with
  | (i,d)::as, (j,e)::bs =>
    if i == j then (i, min d e)::gcd as bs
    else if i < j then gcd m bs
    else gcd as n
  | _, _ => []

def div? (m n : Mon) : Option Mon :=
  match m, n with
  | _, [] => some m
  | [], _ => none
  | (i,d)::as, (j,e)::bs => do
    if i == j then
      if d == e then div? as bs
      else if d < e then none
      else return (i,d-e)::(← div? as bs)
    else if i < j then none
    else return (i,d)::(← div? as n)

def term (atom : Nat → Atom) (k : Int) : Mon → H
  | [] => .int k
  | (i,d)::m => H.mk (atom i) d (term atom k m) H.zero

def deg (m : Mon) := m.foldl (fun k p => k + p.2) 0

def ok (m : Mon) : Bool := m.length ≤ 64 && m.deg.log2 < 2048

end Mon

/-- Integer polynomial in slot variables. Strictly decreasing monomials, nonzero coefficients. -/
@[expose] def Coeff := List (Mon × Int) deriving BEq, Hashable, Inhabited

namespace Coeff

def ofInt (k : Int) : Coeff := if k == 0 then [] else [(.unit, k)]
def zero : Coeff := []
def one : Coeff := ofInt 1
def negOne : Coeff := ofInt (-1)
def var (i : Nat) : Coeff := [(.var i, 1)]

def isZero : Coeff → Bool := List.isEmpty

def isOne : Coeff → Bool
  | [([],k)] => k == 1
  | _ => false

def sign : Coeff → Ordering
  | [] => .eq
  | (_,k)::_ => compare k 0

def neg (x : Coeff) : Coeff := x.map fun (m,k) => (m,-k)

/-- Merge. -/
partial def add (x y : Coeff) : Coeff := go x y []
where
  go (x y : Coeff) (acc : List (Mon × Int)) : Coeff :=
    match x, y with
    | [], _ => List.reverseAux acc y
    | _, [] => List.reverseAux acc x
    | (m,k)::as, (n,l)::bs =>
      match Mon.cmp m n with
      | .gt => go as y ((m,k)::acc)
      | .lt => go x bs ((n,l)::acc)
      | .eq =>
        let v := k+l
        go as bs (if v == 0 then acc else ((m,v)::acc))

def shift (x : Coeff) (m : Mon) (k : Int) : Coeff :=
  x.map fun (n,l) => (m.mul n, k*l)

def mul (x y : Coeff) : Coeff :=
  if x.isOne then y
  else if y.isOne then x
  else match y with
    | [] => []
    | [(m,k)] => x.shift m k
    | _ => x.foldl (fun z (m,k) => add z (y.shift m k)) []

def term (atom : Nat → Atom) (x : Coeff) : CoreM H :=
  x.foldlM (fun a (m,k) => return (← a.add (m.term atom k)).1) H.zero

def ok (x : Coeff) : Bool :=
  x.length ≤ 48 && x.all (fun (m,k) => k.natAbs.log2 < 65536 && m.ok)

/-- Normalize a row of coefficients, dividing out integer content and common monomial.
The caller doesn't need these factors: only the final conflict row matters. -/
def factor (x : Coeff) (g : Mon × Nat) : Mon × Nat := Id.run do
  let mut g := g
  for (m,k) in @id (List _) x do
    g := (g.1.gcd m, g.2.gcd k.natAbs)
    if g.2 == 1 && g.1.isUnit then break
  return g

def div (x : Coeff) (g : Mon × Nat) : Coeff :=
  x.map fun (m,k) => ((m.div? g.1).get!, k.tdiv g.2)

end Coeff

/-! ## Sparse polynomials in *all* variables

Outer monomials correspond to LP unknowns (except the unit monomial).
Slot variables are inside coefficients. -/

/-- Same type doubles as tableau vector; see below. -/
@[expose] def Poly := List (Mon × Coeff) deriving BEq, Hashable, Inhabited

namespace Poly

def coeff (c : Coeff) : Poly := if c.isZero then [] else [(.unit,c)]
def ofInt (i : Int) : Poly := coeff (.ofInt i)
def one : Poly := ofInt 1
def var (i : Nat) : Poly := [(.var i,.one)]
def neg (p : Poly) : Poly := p.map fun (m,c) => (m,c.neg)
def ofMon (m : Mon) (c : Coeff := .one) : Poly :=
  if c.isZero then [] else [(m,c)]

partial def add (x y : Poly) : Poly := go x y []
where
  go (x y : Poly) (acc : List (Mon × Coeff)) : Poly :=
    match x, y with
    | [], _ => List.reverseAux acc y
    | _, [] => List.reverseAux acc x
    | (m,c)::as, (n,d)::bs =>
      match Mon.cmp m n with
      | .gt => go as y ((m,c)::acc)
      | .lt => go x bs ((n,d)::acc)
      | .eq =>
        let e := c.add d
        go as bs (if e.isZero then acc else ((m,e)::acc))

def scale (x : Poly) (c : Coeff) : Poly :=
  if c.isOne then x else if c.isZero then [] else
  x.map fun (m,d) => (m,d.mul c)

def shift (x : Poly) (m : Mon) (c : Coeff := .one) : Poly :=
  if m.isUnit then x.scale c else if c.isZero then [] else
  x.map fun (n,d) => (m.mul n, d.mul c)

def lead? (x : Poly) : Option Mon := x.head?.map (·.1)

def const? : Poly → Option Coeff
  | [] => some .zero
  | [([],c)] => some c
  | _ => none

def get : Poly → Mon → Coeff
  | [], _ => .zero
  | (m,c)::xs, n =>
    match Mon.cmp m n with
    | .lt => .zero
    | .eq => c
    | .gt => Poly.get xs n

-- Guardrails for common modes of polynomial blowup.

def check (x : Poly) : CoreM Unit := do
  checkSystem "price polynomial"
  let mut size := 0
  for (m,c) in @id (List _) x do
    size := size + c.length
    unless size ≤ 256 && m.ok && c.ok do
      throwError "price: polynomial size explosion"

def mul (x y : Poly) : CoreM Poly := do
  let mut z : Poly := []
  for (m,c) in @id (List _) x do
    z := z.add (y.shift m c)
    z.check
  return z

partial def pow (x : Poly) (n : Nat) : CoreM Poly := do
  if n == 0 then return one
  if n == 1 then return x
  let y ← x.pow (n/2)
  let y ← y.mul y
  if n%2 == 1 then y.mul x else return y

def degree (x : Poly) : Nat := x.foldl (fun n p => max n p.1.deg) 0

def terms (x : Poly) : List (Mon × Coeff) := x

end Poly

/-! ## Tableau -/

namespace Tableau

/-
Dictionary simplex, exact polynomials as coefficients. Pivots don't divide;
instead we cancel integer and monomial content in each row.
This algorithm isn't guaranteed to keep coefficients small; if they
explode we give up. Sparse systems with simple equality pivots work best.

Constraint j introduces slack variable s_j:
  s_j = lhs - eps_j,
where eps_j is infinitesimal if strict, 0 otherwise. The vector of
multipliers in a conflict appears in the coefficients of the slacks.

Nonbasic variables always at zero. Slacks must be nonnegative
(and equality slacks must be zero). A violated basic slack can pivot to
zero via any nonbasic variable that is free or has a feasible sign.

Each tableau row expressed as poly(vector)=0, with a negative coefficient
for the row's basic variable. Vector order descending:
 * unknowns (monomials using variable ids >0)
 * slacks (latest first, encoded as [(0,k+2)])
 * infinitesimal, unit.
-/

def slack (i : Nat) : Mon := [(0,i+2)]
def eps : Mon := [(0,1)]

inductive Kind where
  | free
  | band (id : Nat)
  | fixed

def kind : Mon → Kind
  | [] | [(0,1)] => .fixed
  | [(0,j+2)] => .band j
  | _ => .free

/-- After eliminating, we may divide through by a positive factor.
The hint is typically a product of pivot denominators. -/
def shrink (p : Poly) (hint : Coeff) : Poly := Id.run do
  let (m,k) :: _ := hint | return p
  let mut g := (m,k.natAbs)
  for (_,d) in p.terms do
    if g.2 == 1 && g.1.isUnit then return p
    g := d.factor g
  return p.map fun (n,d) => (n,d.div g)

structure Row where
  v : Mon
  p : Poly
  den : Coeff  -- positive
  deriving Inhabited

def mkRow (v : Mon) (p : Poly) : Row :=
  ⟨v,p,(p.get v).neg⟩

def Row.start (j : Nat) (tag : Tag) (p : Poly) : Row :=
  let p := if tag == .strict then p.add (.ofMon eps .negOne) else p
  ⟨slack j, p.add (.ofMon (slack j) .negOne), .one⟩

def Row.elim (r q : Row) (c : Coeff) : CoreM Row := do
  -- r has q.v coefficient c
  let t := (r.p.scale q.den).add (q.p.scale c)
  let t := shrink t (t.get r.v)
  t.check
  return mkRow r.v t

structure Conflict where
  weights : Array (Nat × Coeff)
  deriving Inhabited

/-- No entering variable for an oriented violation (constant part including infinitesimal negative).
The equation has only slacks. Negating its slack coefficients gives multipliers.
Adding the negated constant (>=0) cancels to zero; if the constant is zero
the negative eps coefficient ensures a positive multiplier on a strict slack.
-/
def conflict (p : Poly) : Conflict :=
  ⟨p.foldl (fun out (m,c) =>
    match kind m with
    | .band j => out.push (j,c.neg)
    | _ => out) #[]⟩

abbrev TabM := ExceptT Conflict CoreM

/-! Lazy dual simplex. Store tableau rows only for basic *free*
variables; recompute slack rows when needed for pivots or conflict.
Preindex incidence in original constraints. A dirty bitset records which
slacks might be violated. -/

/-- Value `(main + tiny*eps)/den`, with positive denominator. -/
structure Val where
  den : Coeff
  main : Coeff
  tiny : Coeff
  deriving Inhabited

def Val.sign (z : Val) : Ordering :=
  match z.main.sign with
  | .eq => z.tiny.sign
  | c => c

def Val.scaledAdd (x y : Val) (c : Coeff) : CoreM Val := do
  checkSystem "price value"
  let z : Val ←
    if x.sign == .eq then pure ⟨y.den, y.main.mul c, y.tiny.mul c⟩
    else if x.den == y.den then
      pure ⟨x.den, x.main.add (y.main.mul c), x.tiny.add (y.tiny.mul c)⟩
    else do
      let d := c.mul x.den
      unless d.length ≤ 96 do throwError "price: model size explosion"
      pure { den := x.den.mul y.den
             main := (x.main.mul y.den).add (y.main.mul d)
             tiny := (x.tiny.mul y.den).add (y.tiny.mul d) }
  unless z.den.ok && z.main.ok && z.tiny.ok do
    throwError "price: model size explosion"
  return z

structure Constraint where
  tag : Tag
  p : Poly
  deriving Inhabited

structure Active where
  row : Row
  value : Val
  sign : Ordering
  deriving Inhabited

def Row.active (r : Row) : Active :=
  let z := { den := r.den, main := r.p.get .unit, tiny := r.p.get eps }
  ⟨r,z,z.sign⟩

structure Tab where
  cs : Array Constraint := #[]
  -- original constraint ids involving a given free variable
  uses : PersistentHashMap Mon Nat := {}
  dirty : Nat := 0
  -- nonbasic slacks
  tight : Nat := 0
  -- active rows, lookup from basic free variable
  rows : Array Active := #[]
  basic : PersistentHashMap Mon Nat := {}
  -- for each variable that could enter, a bitset of active row positions
  -- that could contain it
  columns : PersistentHashMap Mon Nat := {}
  deriving Inhabited

def bit (i : Nat) := 1 <<< i
def diff (a mask : Nat) := a ^^^ (a &&& mask)

def Tab.add (t : Tab) (tag : Tag) (p : Poly) : Tab :=
  let b := bit t.cs.size
  let uses := p.foldl (fun s (m,_) =>
    if m.isUnit then s else s.insert m ((s.findD m 0) ||| b)) t.uses
  { t with uses, dirty := t.dirty ||| b, cs := t.cs.push ⟨tag,p⟩ }

/-- Evaluate sign of a slack from original RHS at the current values. -/
def Tab.test (t : Tab) (j : Nat) : CoreM Ordering := do
  checkSystem "price rows"
  let a := t.cs[j]!
  let mut z : Val := ⟨.one,a.p.get .unit, if a.tag == .strict then .negOne else .zero⟩
  for (m,c) in a.p.terms do
    if let some i := t.basic.find? m then
      let r := t.rows[i]!
      if r.sign != .eq then z ← z.scaledAdd r.value c
  return z.sign

def Tab.reduce (t : Tab) (j : Nat) : CoreM Row := do
  let a := t.cs[j]!
  let mut r := Row.start j a.tag a.p
  for (m,_) in a.p.terms do
    if let some i := t.basic.find? m then
      r ← r.elim t.rows[i]!.row (r.p.get m)
  return r

def Tab.changed (t : Tab) (v : Mon) : Tab :=
  { t with dirty := t.dirty ||| t.uses.findD v 0 }

partial def Tab.eliminate (t : Tab) (q : Row) (mask : Nat) : CoreM Tab := do
  if mask == 0 then return t
  let i := mask.log2
  let mask := mask ^^^ bit i
  let r := t.rows[i]!.row
  let c := r.p.get q.v
  if c.isZero then Tab.eliminate t q mask
  else
    let r ← r.elim q c
    let t := t.changed r.v
    Tab.eliminate { t with rows := t.rows.set! i r.active } q mask

def Tab.can (t : Tab) : Mon → Bool := fun m =>
  match kind m with
  | .fixed => false
  | .band j => t.cs[j]!.tag != .zero
  | .free => true

/-- Update column incidence after pivoting in q.v. Elimination can add new
terms to an affected row only if present in q.p, so extend their incidence sets
by the set of all potentially affected rows (including new row if q.v is free).
Stale entries are OK. -/
def Tab.cols (t : Tab) (q : Row) (mask : Nat) : Tab :=
  let columns := q.p.foldl (fun s (m,_) =>
    if m != q.v && t.can m then s.insert m ((s.findD m 0) ||| mask) else s)
    (t.columns.erase q.v)
  { t with columns }

/-- Make slack j nonbasic (= tight), v basic (slack or free). Basic
free variables stay basic forever, so rows need never be deleted.
Eliminate v from these rows using q, marking dirty all constraints
involving the basic variables of affected rows, since these variables
could have changed value. If v free, add q and mark its uses too. -/
def Tab.pivot (t : Tab) (r : Row) (j : Nat) (v : Mon) (coeff : Coeff) : CoreM Tab := do
  let q : Row := if coeff.sign == .lt then ⟨v,r.p,coeff.neg⟩ else ⟨v,r.p.neg,coeff⟩
  let mask := t.columns.findD v 0
  let t ← t.eliminate q mask
  let t := { t with tight := t.tight ||| bit j }
  if let .band i := kind v then
    let t := t.cols q mask
    return { t with tight := t.tight ^^^ bit i }
  let k := t.rows.size
  let t := (t.changed v).cols q (mask ||| bit k)
  return { t with rows := t.rows.push q.active, basic := t.basic.insert v k }

-- Simplex heuristic for nonzero coefficients.

def nicer (a b : Coeff) : Bool :=
  if a.tail.isEmpty != b.tail.isEmpty then a.tail.isEmpty else
  let (m,k) := a.head!
  let (n,l) := b.head!
  match Mon.cmp m n with
  | .gt => true
  | .lt => false
  | .eq => k.natAbs > l.natAbs

/-- Free variables first (greater monomials), then try to use
simple large pivots, falling back on insertion order. -/
def Tab.enter? (t : Tab) (r : Row) (want : Ordering) (bland : Bool) : Option (Mon × Coeff) := Id.run do
  let mut best := none
  for (m,c) in r.p.terms do
    match kind m with
    | .free => return some (m,c)
    | .band j =>
      if m != r.v && t.cs[j]!.tag != .zero && c.sign == want then
        if bland || best.all (fun (_,d) => nicer c d) then best := some (m,c)
    | .fixed => pure ()
  return best

/-- Find and remove first violated slack from dirty. -/
partial def Tab.leaving (t : Tab) (mask : Nat) : CoreM (Option (Nat × Ordering × Nat)) := do
  if mask == 0 then return none
  let rest := mask &&& (mask-1)
  let j := (mask ^^^ rest).log2
  let sign ← t.test j
  if sign == .lt then return some (j,.gt,rest)
  if sign == .gt && t.cs[j]!.tag == .zero then return some (j,.lt,rest)
  t.leaving rest

-- Track repeats of a periodic checkpoint to detect cycling, at which point
-- try Bland-style tie breaking. In any case give up after too many pivots.

partial def Tab.solve (t : Tab) (n := 0) (checkpoint : Nat := 0) (bland := false) : TabM Tab := do
  let some (j,want,dirty) ← t.leaving (diff t.dirty t.tight) |
    return { t with dirty := 0 }
  checkSystem "price simplex"
  let r ← t.reduce j
  if n > 20000 then throwError "price: too many pivots"
  let bland := bland || (n != 0 && t.tight == checkpoint)
  let checkpoint := if (n &&& (n-1)) == 0 then t.tight else checkpoint
  let some (v,c) := t.enter? r want bland |
    throwThe Conflict (conflict (if want == .lt then r.p.neg else r.p))
  Tab.solve (← Tab.pivot { t with dirty } r j v c) (n+1) checkpoint bland

end Tableau

/-! ## Reifying polynomials -/

open Grow

structure Basis where
  aliases : Aliases := {}
  slots : PersistentHashMap Expr Nat := {}
  atoms : PersistentHashMap Expr Nat := {}
  vars : PersistentHashMap Nat Expr := {}
  memo : PersistentHashMap Expr Poly := {}
  next : Nat := 0
  deriving Inhabited

abbrev BasisM := StateRefT Basis CoreM

namespace Basis

def withSlots (xs : Array Expr) : Basis := Id.run do
  let mut slots : PersistentHashMap Expr Nat := {}
  let mut vars : PersistentHashMap Nat Expr := {}
  for i in [:xs.size] do
    slots := slots.insert xs[i]! (i+1)
    vars := vars.insert (i+1) xs[i]!
  return { slots, atoms := slots, vars, next := xs.size+1 }

-- Greater IDs pivot first. Rule of thumb: "complicated" expressions
-- defined in terms of others make good pivots.

def fresh (x : Expr) : BasisM Poly := do
  let j := (← get).next
  if j >= 65536 then throwError "price: too many variables"
  let i := x.approxDepth.toNat * 65536 + j
  modify fun b => { b with atoms := b.atoms.insert x i, vars := b.vars.insert i x, next := j+1 }
  return .var i

-- To avoid expanding expensive powers appearing e.g. in a magnitude-only
-- comparison. Always expand small powers.

def expandPow (p : Poly) (n : Nat) : Bool :=
  if n ≤ 4 then true
  else match p with
    | [] => true
    | [(_, [(_,k)])] => k.natAbs == 1 ||
      (n * (k.natAbs.log2+1) < 32768)
    | _ => false

partial def polynomial (x : Expr) : BasisM Poly := withIncRecDepth do
  checkSystem "price reify"
  if let some p := (← get).memo.find? x then return p
  let p ← compute x
  modify fun b => { b with memo := b.memo.insert x p }
  return p
where
  compute (x : Expr) : BasisM Poly := do
    if let some i := (← get).slots.find? x then return .coeff (.var i)
    if let some (y,_) := (← get).aliases.find? x then return ← polynomial y
    match_expr (meta := false) x with
    | nil => return []
    | one => return .one
    | nat n =>
      let k := n.rawNatLit?.get!
      if k.log2 >= 65536 then throwError "price: numeral too large"
      return .ofInt k
    | neg y => return (← polynomial y).neg
    | plus y z =>
      let p := (← polynomial y).add (← polynomial z)
      p.check
      return p
    | times y z => (← polynomial y).mul (← polynomial z)
    | Grow.mul n y => polynomial (call ``times #[call ``nat #[n], y])
    | pow y n =>
      let p ← polynomial y
      let k := n.rawNatLit?.get!
      if k.log2 < 256 && expandPow p k then p.pow k
      else fresh x
    | _ => fresh x

def getVar (b : Basis) (i : Nat) : Atom := ⟨i, b.vars.find! i⟩
def atom? (b : Basis) (x : Expr) : Option Nat := b.atoms.find? x

end Basis

/-! ## Incremental constraints engine and certificate extraction -/

/-- Input: proof of Claim tag x, possibly under local assumptions.
Only input proofs used in the conflict occur in the resulting proof. -/
inductive Source where
  | given (x proof : Expr)
  | shift (idx : Nat) (m : Mon)
  | product (left right : Nat)
  | square (m : Mon)
  deriving Inhabited

structure Entry where
  tag : Tag
  poly : Poly
  source : Source
  -- generation, independent of leading-term shifts
  cost : Nat := 0
  deriving Inhabited

/-- Index used for the routine equality lifts. -/
structure ShiftIndex where
  pos : Nat := 0
  leaders : Array (Nat × Mon) := #[]
  targets : Array Mon := #[]
  seen : PersistentHashSet Mon := {}
  deriving Inhabited

/-- Index for the stronger nonlinear lift heuristic. -/
structure ProductIndex where
  pos : Nat := 0
  targets : Array Mon := #[]
  moment : PersistentHashMap Mon (List Nat) := {}
  deriving Inhabited

structure Engine where
  basis : Basis
  entries : Array Entry := #[]
  -- simple dedup heuristic
  seen : PersistentHashMap Poly Tag := {}
  tab : Tableau.Tab := {}
  shifts : ShiftIndex := {}
  prods : ProductIndex := {}
  deriving Inhabited

namespace Engine

def init (slots : Array Expr) (aliases : Aliases) : Engine :=
  { basis := { Basis.withSlots slots with aliases } }

def push (e : Engine) (r : Entry) : Engine := Id.run do
  -- ignore (heuristic) tautologies in slots alone
  if let some c := r.poly.const? then
    if r.tag == .zero && c.isZero then return e
    if r.tag == .weak && c.sign != .lt then return e
    if r.tag == .strict && c.sign == .gt then return e
  if let some tag := e.seen.find? r.poly then
    if tag == r.tag || r.tag == .weak then return e
  return { e with entries := e.entries.push r, seen := e.seen.insert r.poly r.tag }

def add (e : Engine) (tag : Tag) (x proof : Expr) (cost : Nat := 0) : CoreM Engine := do
  let (poly,basis) ← (Basis.polynomial x).run e.basis
  return push { e with basis } { tag, poly, source := .given x proof, cost }

/-- Given conflict weights, build an explicit proof. The oracle and
certificate code use different polynomial representations, but agree
on which expressions are treated as atoms. -/
partial def certificate (e : Engine) (h : Hierarchy) (c : Tableau.Conflict) : CoreM Expr :=
  ((build.run' {}).run' {})
where
  build : StateRefT (_root_.Std.HashMap Nat Evidence) NFCertM Expr := do
    let coeff := Coeff.term e.basis.getVar
    let mut es := #[]
    for (j,k) in c.weights do
      let a ← derive j
      es := es.push (← Evidence.scale h a (← coeff k))
    -- Try to cheaply cancel high variables first.
    if es.size ≤ 80 then
      let mut q := es.toList.mergeSort (fun a b => a.poly.top >= b.poly.top)
      repeat
        let a :: b :: rest := q | break
        if a.poly.top < h.size then break
        q := insertEvidence rest (← a.add b)
      es := q.toArray
    (← combine es 0 es.size).finish h
  insertEvidence (xs : List Evidence) (e : Evidence) : List Evidence :=
    match xs with
    | [] => [e]
    | x::xs' =>
      if e.poly.top > x.poly.top then e::xs
      else x :: insertEvidence xs' e
  derive (j : Nat) : StateRefT (_root_.Std.HashMap Nat Evidence) NFCertM Evidence := do
    if let some a := (← get)[j]? then return a
    let row := e.entries[j]!
    let a ←
      match row.source with
      | .given x pf => Evidence.claim ⟨e.basis.atom?,e.basis.aliases⟩ row.tag x pf
      | .shift k m => do Evidence.scale h (← derive k) (m.term e.basis.getVar 1)
      | .product k l => do Evidence.mul (← derive k) (← derive l)
      | .square m => Evidence.square (m.term e.basis.getVar 1)
    modify (·.insert j a)
    return a
  combine (es : Array Evidence) (i j : Nat) : CoreM Evidence := do
    if i+1 >= j then return es[i]!
    else
      let k := (i+j)/2
      Evidence.add (← combine es i k) (← combine es k j)

abbrev SolveM := ExceptT Expr CoreM

/-- Bring tableau up to date and solve. Throws the proof on success. -/
def simplex (e : Engine) (h : Hierarchy) : SolveM Engine := do
  if e.entries.size > 6000 then throwError "price: too many rows"
  let mut tab := e.tab
  for i in [tab.cs.size:e.entries.size] do
    checkSystem "price tableau"
    let r := e.entries[i]!
    tab := tab.add r.tag r.poly
  match ← tab.solve.run with
  | .error c => throwThe Expr (← e.certificate h c)
  | .ok result => return { e with tab := result }

/-! ## Nonlinear lifting

Mostly we need only substitution of equalities into monomials. Lift each
equality by the multiplier monomial needed to cancel its leader against a
monomial present in the problem. Repeating handles, for example, division
by slot-polynomial expressions.

As a stronger heuristic we also multiply inequalities together, again
driven by target monomials. Generate if the two have a pair of nonconstant
terms whose product is a target. To mitigate blowup:

* use top-degree terms as factors and targets;
* limit degree (of targets) and cost. Product cost is sum of costs
  of factors plus one. Input costs are set in Search;
* stop generation when we have too many rows (soft limits).
-/

def shiftLimit := 2000
def productLimit := 1800
def costLimit := 7
def degreeLimit := 6

def liftEq (e : Engine) (j : Nat) (m : Mon) (extra : Nat := 0) : Engine :=
  let r := e.entries[j]!
  push e { tag := .zero, poly := r.poly.shift m,
           source := .shift j m, cost := r.cost + extra }

def reduceTerm (e : Engine) (j : Nat) (leader target : Mon) : Engine :=
  match target.div? leader with
  | some m => if m.isUnit then e else liftEq e j m
  | _ => e

def shiftBatch (e : Engine) : CoreM Engine := do
  let mut s := e
  let mut idx := s.shifts
  for i in [idx.pos:s.entries.size] do
    if s.entries.size > shiftLimit then break
    let r := s.entries[i]!
    for (m,_) in r.poly.terms do
      if s.entries.size > shiftLimit then break
      if idx.seen.contains m then continue
      let d := m.deg
      if d < 2 || d > 24 then continue
      checkSystem "price shifts"
      idx := { idx with targets := idx.targets.push m, seen := idx.seen.insert m }
      for (j,n) in idx.leaders do
        s := s.reduceTerm j n m
    -- a lift of an equality never itself needs lifting anew
    if r.tag == .zero then
      if let .given .. := r.source then
        if let some leader := r.poly.lead? then
          if !leader.isUnit then
            checkSystem "price shifts"
            for m in idx.targets do
              if s.entries.size > shiftLimit then break
              s := s.reduceTerm i leader m
            idx := { idx with leaders := idx.leaders.push (i,leader) }
  return { s with shifts := { idx with pos := e.entries.size } }

partial def lightSolve (e : Engine) (h : Hierarchy) : SolveM Engine := do
  let e ← e.simplex h
  if e.entries.size == e.shifts.pos || e.entries.size > shiftLimit then return e
  let next ← e.shiftBatch
  if next.entries.size == e.entries.size then return next
  checkSystem "price reduction"
  lightSolve next h

def factors : Mon → Array (Mon × Mon)
  | [] => #[(.unit,.unit)]
  | (i,d)::m => Id.run do
    let mut fs := #[]
    for (a,b) in factors m do
      fs := fs.push ((i,d)::a,b)
      fs := fs.push (a,(i,d)::b)
      for k in [1:d] do
        fs := fs.push ((i,k)::a,(i,d-k)::b)
    return fs

def squareLift (e : Engine) (m : Mon) : Engine :=
  push e { tag := .weak, poly := .ofMon (m.mul m), source := .square m, cost := 1 }

-- Current factor i has a term m with m*mult a target.

def atFactor (e : Engine) (idx : ProductIndex) (i : Nat) (mult : Mon) : CoreM Engine := do
  if e.entries.size > productLimit then return e
  checkSystem "price products"
  let a := e.entries[i]!
  if a.cost >= costLimit then return e
  if a.tag == .zero then
    -- If it was already lifted, multiplying by another monomial to
    -- match a target is redundant (or beyond our search goal).
    if let .given .. := a.source then return e.liftEq i mult 1
    return e
  let mut s := e
  for j in idx.moment.findD mult [] do
    let b := s.entries[j]!
    let cost := a.cost + b.cost + 1
    if cost > costLimit || b.tag == .zero then continue
    s := push s { tag := a.tag.mul b.tag, poly := ← a.poly.mul b.poly,
                  source := .product i j, cost }
  return s

def atTarget (e : Engine) (idx : ProductIndex) (m : Mon) : CoreM Engine := do
  let mut s := e
  for (a,b) in factors m do
    if a.isUnit || b.isUnit then continue
    if a == b then s := s.squareLift a
    for i in idx.moment.findD a [] do
      s ← s.atFactor idx i b
  return s

def productBatch (e : Engine) : CoreM Engine := do
  let mut s := e
  let mut idx := s.prods
  for i in [idx.pos:s.entries.size] do
    if s.entries.size > productLimit then break
    let r := s.entries[i]!
    let deg := r.poly.degree
    for (m,_) in r.poly.terms do
      let d := m.deg
      if d == 0 || d > degreeLimit then continue
      if d != deg then continue
      checkSystem "price products"
      let prev := idx.moment.findD m []
      idx := { idx with moment := idx.moment.insert m (i :: prev) }
      if d < degreeLimit && r.cost < costLimit then
        for t in idx.targets do
          if let some mult := t.div? m then
            if !mult.isUnit then s ← s.atFactor idx i mult
      if prev.isEmpty && d >= 2 then
        s ← s.atTarget idx m
        idx := { idx with targets := idx.targets.push m }
    checkSystem "price products"
  return { s with prods := { idx with pos := e.entries.size } }

partial def fullSolve (e : Engine) (h : Hierarchy) : SolveM Engine := do
  let e ← e.lightSolve h
  if e.entries.size == e.prods.pos || e.entries.size > productLimit then return e
  let next ← e.productBatch
  if next.entries.size == e.entries.size then return next
  fullSolve next h

end Engine

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction
