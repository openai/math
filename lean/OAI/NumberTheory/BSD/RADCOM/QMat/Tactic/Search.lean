module

public import Lean

/-!
Untrusted search engine for `qmat`.
We look for a proof certificate consisting of a rational linear combination of linear
contexts applied to the input equations. Contexts here are quite simple: we can use a
matrix equation under one trace, or to rewrite a subword; and in all cases we can scale
by any (possibly matrix) monomial allowed by shape. This form of certificates is designed
to allow composing and linearly combining the consequences (with taking adjoints of
matrix equations treated separately, before search).

After expanding both sides of the goal and input equations as polynomials, we do search
on the incidence graph between monomials (of goal shape) and the possible certificate
rows they occur in, doing Gaussian elimination over the rationals on the fly.
-/

public meta section

namespace OAI.NumberTheory.BSD.RADCOM.QMatTac

abbrev Axis := Nat

inductive Shape where
| real
| mat (i j : Axis)
deriving Inhabited, BEq, Hashable, Repr

structure Letter where
  atom : Nat
  flip : Bool
  i : Axis
  j : Axis
  herm : Bool
deriving Inhabited, BEq, Ord, Hashable, Repr

abbrev Word := List Letter

inductive Sym where
| atom (n : Nat)
| tr (i : Axis) (w : Word)
deriving Inhabited, BEq, Ord, Hashable, Repr

/-- Monomial; scalar symbols in decreasing order followed by a matrix word. If
ambient shape is real, the word must be empty. All trace symbols use canonical
representatives modulo word rotation and adjunction. -/
structure Mon where
  sc : List Sym
  w : Word := []
  -- cached to make comparisons cheaper
  weight : Nat
deriving Inhabited, BEq, Hashable, Repr

def Sym.weight : Sym → Nat
| .atom _ => 1
| .tr _ w => w.length + 1

def mon (sc : List Sym) (w : Word := []) : Mon :=
  ⟨sc, w, sc.foldl (fun n s => n + s.weight) w.length⟩

def Letter.adj (x : Letter) : Letter :=
  if x.herm then x else { x with flip := !x.flip, i := x.j, j := x.i }

def Word.adj (w : Word) : Word :=
  w.reverse.map Letter.adj

def start (i : Axis) (w : Word) : Axis :=
  match w with
  | x :: _ => x.i
  | [] => i

def mid (i : Axis) (u : Word) : Axis :=
  match u.getLast? with
  | some x => x.j
  | _ => i

structure Neck where
  w : Word
  flip : Bool
  shift : Nat

/-- All adjoint/rotates, including at least the identity for empty word. -/
def necks (w : Word) : List Neck :=
  [false,true].flatMap fun flip =>
    let w := if flip then w.adj else w
    (List.range (max 1 w.length)).map fun s => ⟨w.drop s ++ w.take s, flip, s⟩

def canonicalNeck (w : Word) : Neck :=
  (necks w).foldl (fun a b => if compare b.w a.w == .lt then b else a) ⟨w, false, 0⟩

def trSym (i : Axis) (w : Word) : Sym :=
  let w := (canonicalNeck w).w
  .tr (start i w) w

instance : Ord Mon where
  compare a b := compare a.weight b.weight |>.then (compare a.sc b.sc)
    |>.then (compare a.w b.w)

def geq (a b : Sym) : Bool := (compare a b).isGE

def Mon.mul (a b : Mon) : Mon :=
  ⟨a.sc.merge b.sc geq, a.w ++ b.w, a.weight + b.weight⟩

def Mon.adj (a : Mon) : Mon :=
  { a with w := a.w.adj }

def Mon.tr (a : Mon) (i : Axis) : Mon :=
  ⟨a.sc.merge [trSym i a.w] geq, [], a.weight + 1⟩

abbrev Poly := List (Mon × Rat)

/-- Action on a rule (possibly adjointed before search). -/
inductive Op where
| scalar (x : Mon) -- rule is real, result is rule times x
| flank (l r : Word) (sc : List Sym) -- sc l rule r
| close (t : Word) (x : Mon) -- tr(rule t) * x
deriving Inhabited, BEq, Ord, Hashable, Repr

structure Rule where
  id : Nat
  shape : Shape
  p : Poly
deriving Inhabited, Repr

private partial def scQuot? (xs ys : List Sym) : Option (List Sym) :=
  match xs, ys with
  | _, [] => some xs
  | [], _ => none
  | x::xs, y::ys =>
    match compare x y with
    | .eq => scQuot? xs ys
    | .gt => (x :: ·) <$> scQuot? xs (y::ys)
    | .lt => none

private def embeds (shape : Shape) (w : Mon) (fromShape : Shape) (v : Mon) :
    List Op := Id.run do
  if w.weight < v.weight then return []
  let some sc := scQuot? w.sc v.sc | return []
  let .mat j _ := fromShape | return [.scalar (mon sc w.w)]
  let mut ops := []
  if let .mat i _ := shape then
    for k in [:w.w.length + 1] do
      let l := w.w.take k
      let r := w.w.drop k
      if mid i l == j && v.w.isPrefixOf r then
        ops := .flank l (r.drop v.w.length) sc :: ops
  for s in sc do
    if let .tr i t := s then
      for neck in necks t do
        if start i neck.w == j && v.w.isPrefixOf neck.w then
          ops := .close (neck.w.drop v.w.length) (mon (sc.erase s) w.w) :: ops
  return ops.reverse

private def applyMon (op : Op) (shape : Shape) (m : Mon) : Mon :=
  match op, shape with
  | .scalar x, _ => m.mul x
  | .flank l r sc, _ => ((mon sc l).mul m).mul (mon [] r)
  | .close t x, .mat i _ => ((m.mul (mon [] t)).tr i).mul x
  | _, _ => m

/-- Sparse axpy. `a + c b` for nonzero `c`. -/
private partial def axpy {α : Type} [Ord α] (c : Rat) (a b : List (α × Rat)) :
    List (α × Rat) :=
  match a, b with
  | _, [] => a
  | [], _ => b.map fun (y,s) => (y,c*s)
  | (x,r)::a', (y,s)::b' =>
    match compare x y with
    | .gt => (x,r) :: axpy c a' b
    | .lt => (y,c*s) :: axpy c a b'
    | .eq =>
      let t := r + c*s
      let tl := axpy c a' b'
      if t == 0 then tl else (x,t) :: tl

structure Key where
  id : Nat
  op : Op
deriving Inhabited, BEq, Ord, Hashable, Repr

structure Cert where
  p : Poly
  deps : List (Key × Rat)
deriving Inhabited

private def Cert.addmul (a : Cert) (c : Rat) (b : Cert) : Cert :=
  ⟨axpy c a.p b.p, axpy c a.deps b.deps⟩

private def Cert.canonical (p : Poly) : Poly :=
  p.foldr (fun x acc => axpy 1 [x] acc) []

private def row (rule : Rule) (op : Op) : Cert :=
  let p := rule.p.map fun (m,c) => (applyMon op rule.shape m, c)
  -- Close needs re-sort and coefficient combination.
  let p := match op with
    | .close .. => Cert.canonical p
    | _ => p
  ⟨p, [(⟨rule.id,op⟩, 1)]⟩

open Lean (CoreM)

/-- Cheap reductions only. -/
private def leading? (rules : List Rule) (shape : Shape) (m : Mon) :
    CoreM (Option (Rat × Cert)) := do
  for rule in rules do
    Lean.Core.checkSystem "qmat"
    if let some (v, _) := rule.p.head? then
      for op in embeds shape m rule.shape v do
        Lean.Core.checkSystem "qmat"
        let r := row rule op
        if let some (v', d) := r.p.head? then
          if v' == m then return some (d, r)
  return none

private def Cert.checkSize (a : Cert) : CoreM Unit := do
  Lean.Core.checkSystem "qmat"
  let big := fun (c : Rat) => c.num.natAbs.log2 > 4096 || c.den.log2 > 4096
  if a.p.length > 512 || a.deps.length > 512 ||
      a.p.any (big ∘ Prod.snd) || a.deps.any (big ∘ Prod.snd) then
    throwError "qmat: search certificate too large"

private def greedy (fuel : Nat) (rules : List Rule) (shape : Shape) (goal : Cert) :
    CoreM Cert := do
  goal.checkSize
  match fuel, goal.p with
  | n + 1, (m,c)::_ =>
    match ← leading? rules shape m with
    | some (d, r) => greedy n rules shape (goal.addmul (-c/d) r)
    | none => return goal
  | _, _ => return goal

private abbrev Basis := Std.HashMap Mon (Rat × Cert)

private partial def reduce (basis : Basis) (r : Cert) : CoreM Cert := do
  r.checkSize
  match r.p with
  | [] => return r
  | (m,c)::_ =>
    if let some (d,b) := basis[m]? then
      reduce basis (r.addmul (-c/d) b)
    else return r

private def insertBasis (basis : Basis) (r : Cert) : CoreM Basis := do
  let r ← reduce basis r
  return match r.p with
  | [] => basis
  | (m,c)::_ => basis.insert m (c,r)

/- Dijkstra-ish search. Activate goal monomials; activation of a monomial
enqueues buckets of adjacent rows, preferring rows using a leading term,
then smaller degree increases. On row visit, add neighbors, eliminate
and see if the goal becomes a linear combination. -/

private structure Bucket where
  cost : Nat
  points : List (Rule × Mon)

private def buckets (rules : List Rule) : List Bucket := Id.run do
  let mut t : Std.TreeMap Nat (List (Rule × Mon)) := {}
  for rule in rules.reverse do
    let some (head,_) := rule.p.head? | continue
    for (m,_) in rule.p.reverse do
      let cost := if m == head then 0 else 1 + (head.weight - m.weight)
      t := t.alter cost (fun l => some ((rule,m) :: l.getD []))
  return t.toList.map fun (c,ms) => ⟨c,ms⟩

private structure State where
  todo : Std.TreeMap Nat (List (Mon × Bucket)) := {}
  active : Std.HashSet Mon := {}
  visited : Std.HashSet Key := {}
  basis : Basis := {}
  goal : Cert
  fuel : Nat

private def enqueue (bs : List Bucket) (cost : Nat) (st : State) (p : Poly) : State :=
  p.foldr (fun (m,_) st =>
    if st.active.contains m then st
    else
      let todo := bs.foldl (fun t b =>
        t.alter (cost+b.cost) fun l => some ((m,b) :: l.getD [])) st.todo
      { st with todo, active := st.active.insert m }) st

private partial def run (bs : List Bucket) (shape : Shape) (goal : Cert) (fuel : Nat) :
    CoreM Cert := do
  let mut st := enqueue bs 0 { goal, fuel } goal.p
  while st.fuel > 0 do
    Lean.Core.checkSystem "qmat"
    let some (cost, (m,b)::tl) := st.todo.minEntry? | break
    st := { st with
      todo := if tl.isEmpty then st.todo.erase cost else st.todo.insert cost tl
      fuel := st.fuel - 1 }
    for (rule, v) in b.points do
      Lean.Core.checkSystem "qmat"
      if let some (u,_) := rule.p.head? then
        if m.weight + u.weight > v.weight + 80 then continue
      for op in embeds shape m rule.shape v do
        let key := ⟨rule.id, op⟩
        if st.visited.contains key then continue
        let r := row rule op
        st := enqueue bs cost st r.p
        st := { st with
          visited := st.visited.insert key
          basis := ← insertBasis st.basis r
          fuel := st.fuel - 1 }
        st := { st with goal := ← reduce st.basis st.goal }
        if st.goal.p.isEmpty || st.fuel == 0 then return st.goal
  return st.goal

/-- Returned certificate `(p, deps)` means: `p` equals the input goal polynomial
**plus** linear combination of the indicated rows. Success if `p` is empty. -/
def search (rules : List Rule) (shape : Shape) (goal : Poly) (steps : Nat) : CoreM Cert := do
  let init := ⟨goal, []⟩
  let cheap ← greedy 256 rules shape init
  if cheap.p.isEmpty || steps == 0 then return cheap
  else run (buckets rules) shape init steps
