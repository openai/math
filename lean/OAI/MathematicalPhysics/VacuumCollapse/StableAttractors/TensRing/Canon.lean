module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.Core
public meta import Std.Data.TreeMap.Basic

/-!
# Rearrangements in tensor proofs

* AC proof generation used for permuting factors and adding polynomials
* Justifying arbitrary permutations (dummies, factors, user symmetries)
  within a monomial
* The canonicalization algorithm, including Kronecker delta simplification,
  signed atom symmetry orbits, dummy-variable relabeling, and some caches
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing

public meta section
set_option autoImplicit false

open Lean

/-! ## AC -/

variable {α : Type}

abbrev Forest (α : Type) := Option (Cached α)

/-- A forest together with a proof of equality to it. -/
structure ToForest (α : Type) where
  forest : Forest α
  eqn : Eqn
deriving Inhabited

structure AC extends Ops where
  op : Expr
  unit : Expr
  laws : Expr
  leftId : Expr
  rightId : Expr
  congrName : Name

def Ops.addAC (o : Ops) : AC :=
  ⟨o, o.add, o.zero, o.R ``L.addLaws, o.R ``L.add_l, o.R ``L.add_r, ``L.add_congr⟩

def Ops.mulAC (o : Ops) : AC :=
  ⟨o, o.mul, o.one, o.R ``L.mulLaws, o.R ``L.mul_l, o.R ``L.mul_r, ``L.mul_congr⟩

namespace AC

variable (c : AC)

def val : Forest α → Expr
  | none => c.unit
  | some t => t.val

def lId (x : Expr) : Eqn :=
  ⟨mkApp2 c.op c.unit x, x, some <| mkApp c.leftId x⟩

def rId (x : Expr) : Eqn :=
  ⟨mkApp2 c.op x c.unit, x, some <| mkApp c.rightId x⟩

/-- Joining and pruning neutral elements. -/
def join (l r : ToForest α) : ToForest α :=
  let pre := c.congrBin c.op c.congrName l.eqn r.eqn
  match l.forest, r.forest with
  | none, t => ⟨t, c.trans pre (c.lId (c.val t))⟩
  | t, none => ⟨t, c.trans pre (c.rId (c.val t))⟩
  | some x, some y => ⟨some (.join c.op x y), pre⟩

inductive Split (α : Type)
  | left
  | right
  | both (l r : Cached α) (proof? : Option Expr)

def helper (name : Name) : Expr :=
  mkApp3 (mkConst name [c.level]) c.type c.op c.laws

/-- Proof-producing stable binary partition, preserving subtrees lying
fully to one side. -/
def splitTree (p : α → Bool) : Cached α → Split α
  | .leaf _ x => if p x then .left else .right
  | .node _ l r =>
    let pf (a : Expr) (h : Option Expr) := h.getD (refl c.level c.type a)
    match splitTree p l, splitTree p r with
    | .left, .left => .left
    | .right, .right => .right
    | .left, .right => .both l r none
    | .right, .left => .both r l (some <| mkApp2 (c.helper ``L.Laws.comm) l.val r.val)
    | .left, .both x y h =>
      .both (.join c.op l x) y
        (some <| mkApp5 (c.helper ``L.splitLM) l.val r.val x.val y.val (pf r.val h))
    | .right, .both x y h =>
      .both x (.join c.op l y)
        (some <| mkApp5 (c.helper ``L.splitRM) l.val r.val x.val y.val (pf r.val h))
    | .both x y h, .left =>
      .both (.join c.op x r) y
        (some <| mkApp5 (c.helper ``L.splitML) l.val r.val x.val y.val (pf l.val h))
    | .both x y h, .right =>
      .both x (.join c.op y r)
        (some <| mkApp5 (c.helper ``L.splitMR) l.val r.val x.val y.val (pf l.val h))
    | .both x y h, .both u v k =>
      .both (.join c.op x u) (.join c.op y v)
        (some <| mkApp8 (c.helper ``L.splitMM) l.val r.val x.val y.val u.val v.val
          (pf l.val h) (pf r.val k))

def split (p : α → Bool) (src : Forest α) : Forest α × Forest α × Eqn :=
  match src with
  | none => (none, none, c.symm (c.rId c.unit))
  | some t =>
    match c.splitTree p t with
    | .left => (src, none, c.symm (c.rId t.val))
    | .right => (none, src, c.symm (c.lId t.val))
    | .both l r pf? =>
      (some l, some r, ⟨t.val, mkApp2 c.op l.val r.val, pf?⟩)

end AC

/-! ## Signed equations -/

/-- Proof field witnesses lhs = (-) rhs. -/
structure Signed extends Eqn where
  neg : Bool
deriving Inhabited

namespace Ops

variable (o : Ops)

def asEqn (s : Signed) : Eqn :=
  {s with rhs := if s.neg then mkApp o.neg s.rhs else s.rhs}

def pfSigned (s : Signed) : Expr := o.pf (o.asEqn s)

def signedAfter (e : Eqn) (s : Signed) : Signed :=
  let t := o.trans e (o.asEqn s)
  ⟨{t with rhs := s.rhs}, s.neg⟩

def signedMul (s t : Signed) : Signed :=
  if !s.neg && !t.neg then ⟨o.mulEq s.toEqn t.toEqn, false⟩
  else
    ⟨⟨mkApp2 o.mul s.lhs t.lhs, mkApp2 o.mul s.rhs t.rhs,
      some <| mkApp8 (o.R ``L.sign_mul) s.lhs t.lhs s.rhs t.rhs
        (toExpr s.neg) (toExpr t.neg) (o.pfSigned s) (o.pfSigned t)⟩, s.neg ^^ t.neg⟩

def signedTrans (s t : Signed) : Signed :=
  if !s.neg then o.signedAfter s.toEqn t
  else
    ⟨⟨s.lhs, t.rhs,
      some <| mkApp7 (o.R ``L.sign_trans) s.lhs s.rhs t.rhs
        (toExpr s.neg) (toExpr t.neg) (o.pfSigned s) (o.pfSigned t)⟩, s.neg ^^ t.neg⟩

end Ops

/-! ## Factor orientations and monomial rearrangements -/

/-- A symmetry step. -/
inductive Step
  | delta (s : SortId) (x y : Term)
  | use (sym : Symm) (args : Array Term) (rev : Bool)
deriving Inhabited

/-- A path from an atom to a signed atom. -/
structure Path where
  atom : Atom
  neg : Bool := false
  steps : List Step := []  -- reverse order
deriving Inhabited

structure Oriented where
  /-- Source factor index (not counting `none` leaves). -/
  src : Nat
  path : Path
deriving Inhabited

/-- A destination factor tree labeled by source IDs and paths. -/
abbrev Plan := Tree (Option Oriented)

/-- Invert a permutation, possibly partial. -/
def invert (n : Nat) (xs : Array Nat) : Array Nat := Id.run do
  let mut idx := Array.replicate n n
  for i in xs, j in [:xs.size] do idx := idx.set! i j
  return idx

namespace Env

variable (e : Env)

/-- Steps talk about atoms in the source dummy namespace. -/
def step (ds : Array Expr) : Step → Signed
  | .delta s x y =>
    ⟨⟨e.atom ds (.delta s x y), e.atom ds (.delta s y x),
      some <| mkApp3 (e.R ``L.delta_flip) e.sorts[s]!.type (e.term ds x) (e.term ds y)⟩, false⟩
  | .use sym args rev =>
    let ys := args.map (e.term ds)
    let pf := mkAppN sym.proof ys
    let env := {e with ps := ys}
    let a := env.atom #[] sym.lhs
    let b := env.atom #[] sym.rhs
    let fwd : Signed := ⟨⟨a, b, some pf⟩, sym.neg⟩
    if !rev then fwd
    else if sym.neg then
      ⟨⟨b, a, some <| mkApp3 (e.R ``L.turn) a b pf⟩, true⟩
    else
      ⟨e.symm fwd.toEqn, false⟩

/-- Source multiplication tree; trim factor-1 leaves. -/
def trim (ds : Array Expr) (i : Nat) : Factors → ToForest Nat × Nat
  | .leaf none => (⟨none, .rfl e.one⟩, i)
  | .leaf (some a) =>
    let x := e.atom ds a
    (⟨some (.leaf x i), .rfl x⟩, i+1)
  | .node l r =>
    let (x, j) := trim ds i l
    let (y, k) := trim ds j r
    (e.mulAC.join x y, k)

/-- Permute factors, inserting symmetries at the leaves. -/
def orient (ds : Array Expr) (src : Forest Nat) : Plan → Signed
  | .leaf none => ⟨.rfl e.one, false⟩
  | .leaf (some x) =>
    let start : Signed := ⟨.rfl (e.mulAC.val src), false⟩
    x.path.steps.foldr (fun st pf => e.signedTrans pf (e.step ds st)) start
  | .node l r =>
    -- Small factor counts expected here.
    let left := l.foldl (fun xs x => if let some a := x then a.src :: xs else xs) []
    let (x, y, h) := e.mulAC.split left.contains src
    e.signedAfter h (e.signedMul (orient ds x l) (orient ds y r))

def permFun (src dst : Dom) (order : Array Nat) : Expr :=
  let ds := unpack src (.bvar 0)
  mkLam1 (e.ix src).type (e.pack dst (order.map (ds[·]!)))

def idLaw (t : Expr) : Expr := mkLam1 t (refl .zero t (.bvar 0))

/-- Apply reindexing to a body proof under one loose bvar (source tuple).
`order` maps destination dummy indices to source dummy indices; `none`
means no change of domain. -/
def reindex (q : Rat) (src dst : Mono) (order : Option (Array Nat)) (body : Signed) :
    Signed :=
  let a := e.body src
  let b := e.body dst
  let pf? :=
    if order.isNone && body.pf?.isNone then none else
    let fn := match order with
      | none =>
        mkApp (a.args (mkApp (e.A ``L.changeBody) (qExpr q))) b.f
      | some xs =>
        let f := e.permFun src.dom dst.dom xs
        let g := e.permFun dst.dom src.dom (invert xs.size xs)
        let k := b.args (a.args (mkApp (e.A ``L.reindex) (qExpr q)))
        mkApp4 k f g (idLaw a.ix.type) (idLaw b.ix.type)
    some <| mkApp2 fn (toExpr body.neg)
      (mkLam1 a.ix.type (e.pfSigned body))
  ⟨⟨e.val q a, e.val q b, pf?⟩, body.neg⟩

/-- Justify a monomial permutation. -/
def rearrange (q : Rat) (src dst : Mono) (order : Option (Array Nat)) (p : Plan) : Signed :=
  let ds := unpack src.dom (.bvar 0)
  let t := (e.lift.trim ds 0 src.factors).1
  e.reindex q src dst order (e.signedAfter t.eqn (e.lift.orient ds t.forest p))

/-- Turn an overall sign into a coefficient change. -/
def absorb (s : Signed) (q : Rat) (m : Mono) : Eqn :=
  let t := e.asEqn s
  if !s.neg then t else
    let b := e.body m
    let f := b.args (mkApp (e.A ``L.val_neg) (qExpr q))
    e.trans t ⟨t.rhs, e.val (-q) b, some <| mkApp2 f (qExpr (-q)) ttPf⟩

/-- A symmetry of negative sign forces vanishing. -/
def kill (s t : Signed) : Eqn :=
  let (p, n) := if s.neg then (t, s) else (s, t)
  ⟨s.lhs, e.zero, some <|
    mkApp4 (e.A ``L.kill) s.lhs s.rhs (e.pfSigned p) (e.pfSigned n)⟩

end Env

end

/-!
# Canonicalization of a monomial

First eliminate Kronecker deltas (where possible) and vacuous sums. Then find
a canonical form under

* permutation of factors;
* permutation of sums and renaming dummies;
* user signed symmetries on individual atoms.

For the last we precompute the orbit for each atom. To canonize the entire
monomial we recursively individualize dummies; we use canonical forms for
single factors to help choose pivots, and we split connected components
relative to dummies not individualized yet. Like graph canonization generally,
don't expect this to always be efficient on large inputs.

If opposite signs are possible we produce a proof that the monomial is zero.
-/

public meta section
set_option autoImplicit false

open Lean

/-! ## Pattern matching -/

-- Small sets of dummy indices

abbrev Mask := Nat

def bit (i : Nat) : Mask := 1 <<< i

partial def Term.mask : Term → Mask
  | .param _ => 0
  | .dummy i => bit i
  | .app _ xs => xs.foldl (fun b x => b ||| x.mask) 0

def Atom.mask (a : Atom) : Mask :=
  a.args.foldl (fun b x => b ||| x.mask) 0

/-- A partial match of a pattern. Pattern dummies must match target dummies
bijectively onto a subset, disjoint from the images of pattern parameters. -/
structure Subst where
  params : Array (Option Term)
  dummies : Array (Option Nat)
  used : Mask := 0
  blocked : Mask := 0
deriving Inhabited

def Subst.empty (np nd : Nat) : Subst where
  params := Array.replicate np none
  dummies := Array.replicate nd none

namespace Subst

partial def terms (s : Subst) : List Term → List Term → Option Subst
  | [], [] => some s
  | p :: ps, q :: qs => do
    let t ← match p with
      | .param i =>
        if let some q' := s.params[i]! then
          if q == q' then some s else none
        else
          let blocked := s.blocked ||| q.mask
          if s.used &&& blocked != 0 then none
          else some {s with blocked, params := s.params.set! i (some q)}
      | .dummy i =>
        if let .dummy j := q then
          if let some k := s.dummies[i]! then
            if j == k then some s else none
          else if (s.used ||| s.blocked).testBit j then none
          else some {s with used := s.used ||| bit j, dummies := s.dummies.set! i (some j)}
        else none
      | .app f xs =>
        if let .app g ys := q then
          if f == g then terms s xs ys else none
        else none
    terms t ps qs
  | _, _ => none

def atom (s : Subst) (p q : Atom) : Option Subst :=
  if p.head == q.head then s.terms p.args q.args else none

def args? (s : Subst) : Option (Array Term) := s.params.mapM id

end Subst

/-- Canonical form with delayed proof. Given coefficient q, proof is to the
RHS (its coefficient `scale` multiplied by q); `none` means literally zero. -/
structure Normal where
  rhs? : Option Mono
  scale : Rat
  prove : Env → Rat → CoreM Eqn

structure Caches where
  orbits : Std.HashMap Atom (Array Path) := {}
  normals : Std.HashMap Mono Normal := {}

abbrev SolveM := ReaderT Problem (StateRefT Caches CoreM)

namespace Orbit

def next? (sym : Symm) (rev : Bool) (p : Path) : Option Path := do
  let (a, b) := if rev then (sym.rhs, sym.lhs) else (sym.lhs, sym.rhs)
  let s ← (Subst.empty sym.arity 0).atom a p.atom
  let args ← s.args?
  return ⟨b.subst (args[·]!) .dummy, p.neg ^^ sym.neg, .use sym args rev :: p.steps⟩

/-- Signed atom orbit: breadth first search, also visiting a negative
orientation if available. -/
def compute (syms : Array Symm) (a : Atom) : CoreM (Array Path) := do
  let root : Array Path := #[{ atom := a }]
  if let ⟨.delta s, [x, y]⟩ := a then
    if x == y then return root
    return root.push ⟨.delta s y x, false, [.delta s x y]⟩
  let syms := syms.filter (·.lhs.head == a.head)
  if syms.isEmpty then return root
  let mut seen := (∅ : Std.HashSet (Atom × Bool)).insert (a, false)
  let mut result := root
  let mut k := 0
  while k < result.size do
    checkSystem "tens_ring (orbit)"
    let path := result[k]!
    k := k + 1
    for sym in syms do
      for rev in [false, true] do
        let some q := next? sym rev path | continue
        let key := (q.atom, q.neg)
        if !seen.contains key then
          if result.size ≥ 16384 then
            throwError "tens_ring: symmetry orbit too large"
          seen := seen.insert key
          result := result.push q
  return result

end Orbit

def orbit (a : Atom) : SolveM (Array Path) := do
  if let some o := (← get).orbits[a]? then return o
  let o ← Orbit.compute (← read).symsEq a
  modify fun s => {s with orbits := s.orbits.insert a o}
  return o

/-! ## Dummy canonization -/

namespace Canon

structure Labels where
  /-- Target to source -/
  order : Array Nat
  labels : Array Nat
  unknown : Mask
deriving Inhabited

def noLabels (n : Nat) : Labels :=
  ⟨#[], Array.replicate n n, bit n - 1⟩

/-- Give `i` (currently unknown) the next label. -/
def Labels.push (s : Labels) (i : Nat) : Labels :=
  ⟨s.order.push i, s.labels.set! i s.order.size, s.unknown ^^^ bit i⟩

/-- Number dummies by first occurrence. -/
partial def labelTerm (t : Term) : StateM Labels Term := do
  match t with
  | .dummy i =>
    let s ← get
    if !s.unknown.testBit i then return .dummy s.labels[i]!
    set (s.push i)
    return .dummy s.order.size
  | .app f xs => return .app f (← xs.mapM labelTerm)
  | _ => return t

def label (a : Atom) : StateM Labels Atom := do
  return ⟨a.head, ← a.args.mapM labelTerm⟩

structure Trace where
  seq : List Oriented := []
  neg : Bool := false
deriving Inhabited

def Trace.append (x y : Trace) : Trace := ⟨x.seq ++ y.seq, x.neg ^^ y.neg⟩

def Trace.label (x : Trace) : StateM Labels (List Atom) :=
  x.seq.mapM (fun a => Canon.label a.path.atom)

/-- Oriented, ordered, and relabeled factors, and one or two traces
witnessing this code (both signs if two). -/
structure Best where
  code : List Atom := []
  path : Trace := {}
  other? : Option Trace := none
deriving Inhabited

/-- Refresh the code by relabeling in order of first occurrence of
as-yet-unlabeled dummies, extending `s`. -/
def Best.refresh (s : Labels) (b : Best) : Best :=
  {b with code := (b.path.label s).1}

/-- Concatenate traces (new dummies disjoint across components). -/
def combine (s : Labels) (bs : List Best) : Best :=
  (bs.foldr append {}).refresh s
where
  append (x y : Best) : Best := {
    path := x.path.append y.path
    other? := if let some v := x.other? then some (v.append y.path)
      else y.other?.map x.path.append
  }

/-- Minimum, keeping both signs if achieved. -/
def Best.merge (x y : Best) : Best :=
  match compare x.code y.code with
  | .lt => x
  | .gt => y
  | .eq =>
    if x.other?.isSome then x
    else if x.path.neg != y.path.neg then {x with other? := some y.path}
    else y

structure Factor where
  i : Nat
  mask : Mask
  orbit : Array Path
deriving Inhabited

/-- Single factor: minimize over orientations. -/
def single (s : Labels) (f : Factor) : Best := Id.run do
  let mut b := none
  for p in f.orbit do
    let c : Best := {
      code := [(label p.atom s).1]
      path := ⟨[⟨f.i, p⟩], p.neg⟩
    }
    b := some <| if let some old := b then c.merge old else c
  return b.get!

/-- Components connected via unknown dummies. -/
def components (u : Mask) (fs : List Factor) : List (List Factor) :=
  let (live, isolated) := fs.partition (fun f => u &&& f.mask != 0)
  (live.foldl add []).map Prod.snd ++ isolated.map (fun f => [f])
where
  add (xs : List (Mask × List Factor)) (f : Factor) :=
    let m := u &&& f.mask
    let (near, far) := xs.partition (fun p => m &&& p.1 != 0)
    let m' := near.foldl (fun r p => r ||| p.1) m
    (m', f :: near.flatMap Prod.snd) :: far

/-- Choose a set of extensions of the labeling, to branch on. Assumes at
least one factor uses an unknown dummy. -/
def branches (s : Labels) (fs : List Factor) : CoreM (Array Labels) := do
  -- Group unknown dummies by what they'd see if they got the next label.
  let mut cells : Std.TreeMap (List Atom) (Array Nat) := {}
  for i in [:s.labels.size] do
    if !s.unknown.testBit i then continue
    let s' := s.push i
    let mut views := []
    for f in fs do
      if f.mask.testBit i then
        checkSystem "tens_ring (view)"
        views := (single s' f).code ++ views
    if views.isEmpty then continue
    let key := views.mergeSort (fun x y => !(compare x y).isGT)
    cells := cells.insert key ((cells.getD key #[]).push i)
  -- Choose the first smallest cell and try each dummy in turn.
  -- For singleton cells we can label all of them at once.
  let mut smallest := #[]
  let mut batch := s
  for (_, xs) in cells do
    if smallest.isEmpty || xs.size < smallest.size then smallest := xs
    if xs.size == 1 then batch := batch.push xs[0]!
  if smallest.size == 1 then return #[batch]
  return smallest.map s.push

/-- Canonization with dummies in `s` already labeled. Compute an invariant code,
with sign (trace witnessing it); in case of sign ambiguity, it's enough to
return *some* code with traces of both signs.

Why this should work (for completeness of this step, not proof validity):
think of finding an invariant set of candidate (code, sign) and keeping
the minimal code, both signs if attained. Invariant, i.e., under relabeling,
reordering, and reorienting; sign multiplied by sign of reorientation. Thus a
sign-flipping symmetry would imply both signs attained.

* Single factor: evident. For disjoint union, concatenate codes in sorted
  order (ties harmless), refreshing labels since the new dummies were
  numbered separately. I.e. concatenate traces then label in order of
  first occurrence. Resulting code depends only on component codes.
* Single connected component of several factors: has an unlabeled dummy.
  Extension choices in `branches` are equivariant, as each dummy's view is
  invariant (even under reorientation). For each extension recursively
  pick code, then relabel as above from `s`. Compare across extensions.
-/
partial def best (s : Labels) (fs : List Factor) : CoreM Best := do
  checkSystem "tens_ring (canon)"
  if fs.isEmpty then return {}
  if let [f] := fs then return single s f
  let cs := components s.unknown fs
  if cs.length > 1 then
    let parts ← cs.mapM (best s)
    let parts := parts.mergeSort (fun x y => !(compare x.code y.code).isGT)
    return combine s parts
  let mut ans := none
  for s' in ← branches s fs do
    let b := (← best s' fs).refresh s
    if b.other?.isSome then return b
    let b := if let some old := ans then b.merge old else b
    if b.other?.isSome then return b
    ans := some b
  return ans.get!

def plan (t : Trace) : Plan :=
  if t.seq.isEmpty then .leaf none else Tree.ofArray (t.seq.toArray.map some)

def via (e : Env) (q : Rat) (src dst : Mono) (order : Array Nat) (t : Trace) : Signed :=
  let order? := if src.dom == dst.dom && order == Array.range order.size then none else some order
  e.rearrange q src dst order? (plan t)

/-- No vacuous dummies. -/
def finalForm (m : Mono) (sorts : Array SortId) (atoms : Array Atom) : SolveM Normal := do
  let mut fs := []
  for i in [:atoms.size] do
    fs := (⟨i, atoms[i]!.mask, ← orbit atoms[i]!⟩ : Factor) :: fs
  let labels := noLabels sorts.size
  let b ← best labels fs
  let order := (b.path.label labels).2.order
  let dom := Dom.ofSorts (order.map (sorts[·]!))
  let dst : Mono := ⟨dom, Factors.ofAtoms b.code.toArray⟩
  if let some t := b.other? then
    return ⟨none, 0, fun e q => pure <|
      e.kill (via e q m dst order b.path) (via e q m dst (t.label labels).2.order t)⟩
  let scale := if b.path.neg then (-1 : Rat) else 1
  if !b.path.neg && dst == m then
    return ⟨some dst, scale, fun e q => pure <| .rfl (e.val q (e.body m))⟩
  return ⟨some dst, scale, fun e q => pure <| e.absorb (via e q m dst order b.path) q dst⟩

end Canon

/-! ## Deltas and vacuous sums -/

def maxSize := 256

/-- Tree size, stopping once over `maxSize`. Used to guard against
expanding index terms (e.g. a misoriented rule), and for a well-founded
free-index rewrite. -/
partial def Term.addSize (n : Nat) (t : Term) : Nat :=
  if n > maxSize then n else
  match t with
  | .app _ xs => xs.foldl addSize (n+1)
  | _ => n+1

def Term.size := addSize 0

def checkIndices (xs : List Term) : CoreM Unit := do
  if xs.foldl Term.addSize 0 > maxSize then
    throwError "tens_ring: very large index terms; check rewrite orientation"

partial def Term.replace (x y t : Term) : Term :=
  if t == x then y else
  match t with
  | .app f xs => .app f (xs.map (replace x y))
  | _ => t

def Factors.replace (fs : Factors) (x y : Term) : Factors :=
  fs.map (Option.map (Atom.map (Term.replace x y)))

def Factors.cons (a : Atom) (fs : Factors) : Factors :=
  .node (.leaf (some a)) fs

namespace Simplify

/-- A reduction step to the indicated RHS; its coefficient is to
be multiplied by the incoming coefficient. -/
structure Move where
  target : Mono
  scale : Rat := 1
  prove : Env → Rat → Eqn

/-- Delta atom and plan to isolate it at the front. -/
structure Focus where
  s : SortId
  x : Term
  y : Term
  rest : Factors
  plan : Plan

def Focus.atom (f : Focus) : Atom := .delta f.s f.x f.y

def Focus.front (f : Focus) : Factors := .cons f.atom f.rest

def focus (atoms : Array Atom) (i : Nat) (s : SortId) (x y : Term) (rev : Bool) : Focus :=
  let p : Path := ⟨.delta s x y, false, if rev then [.delta s y x] else []⟩
  let os := ((Array.range atoms.size).eraseIdx! i).map
    (fun j => some (⟨j, { atom := atoms[j]! }⟩ : Oriented))
  let tail := if os.isEmpty then .leaf none else Tree.ofArray os
  ⟨s, x, y, Factors.ofAtoms (atoms.eraseIdx! i), .node (.leaf (some ⟨i, p⟩)) tail⟩

/-- Isolate delta and perform an edit justified by a pointwise equality. -/
def edit (m : Mono) (f : Focus) (new : Factors)
    (pf : Env → Array Expr → Expr → Expr → Expr → Expr) : Move :=
  let mid : Mono := ⟨m.dom, f.front⟩
  let dst : Mono := ⟨m.dom, new⟩
  {target := dst, prove := fun e q =>
    let iso := e.rearrange q m mid none f.plan
    let l := e.lift
    let ds := Env.unpack m.dom (.bvar 0)
    let h := pf l ds l.sorts[f.s]!.type (l.term ds f.x) (l.term ds f.y)
    let signed : Signed := ⟨⟨l.factors ds f.front, l.factors ds new, some h⟩, false⟩
    e.trans iso.toEqn (e.reindex q mid dst none signed).toEqn }

def deltaRefl (m : Mono) (f : Focus) : Move :=
  edit m f f.rest fun l ds t x _ =>
    mkApp3 (l.R ``L.delta_refl) t x (l.factors ds f.rest)

/-- Under a free delta factor, rewrite x to y elsewhere. -/
def deltaRw? (m : Mono) (f : Focus) : Option Move :=
  let rest := f.rest.replace f.x f.y
  if rest == f.rest then none else
    some <| edit m f (.cons f.atom rest) fun l ds t x y =>
      let ctx := f.rest.replace f.x (.dummy ds.size)
      let ds' := (ds.map (·.liftLooseBVars 0 1)).push (.bvar 0)
      mkApp4 (l.R ``L.delta_rw) t x y (mkLam1 t (l.lift.factors ds' ctx))

/-- Reindexing to split off dummy d. -/
structure Extract where
  d : Nat
  s : SortId
  order : Array Nat
  remain : Dom

def extract (sorts : Array SortId) (d : Nat) : Extract :=
  ⟨d, sorts[d]!, ((Array.range sorts.size).eraseIdx! d).push d,
    Dom.ofSorts (sorts.eraseIdx! d)⟩

def Extract.dom (x : Extract) : Dom := .pair x.remain (.leaf x.s)

def Extract.ren (x : Extract) (i : Nat) : Term :=
  .dummy (if i == x.d then x.order.size - 1 else if i < x.d then i else i-1)

def elim (m : Mono) (f : Focus) (x : Extract) : Move :=
  let k := x.order.size - 1
  let val := f.y.subst .param x.ren
  let rest := f.rest.map (Option.map (Atom.subst .param x.ren))
  let mid : Mono := ⟨x.dom, Factors.cons (.delta f.s (.dummy k) val) rest⟩
  let dst : Mono := ⟨x.remain, Factors.replace rest (.dummy k) val⟩
  {target := dst, prove := fun e q =>
    let iso := e.rearrange q m mid (some x.order) f.plan
    let i := e.sorts[x.s]!.asIx!
    let j := e.ix x.remain
    let slot := mkLam1 j.type (e.lift.term (Env.unpack x.remain (.bvar 0)) val)
    let ds := (Env.unpack x.remain (.bvar 1)).push (.bvar 0)
    let ctx := mkLam1 j.type (mkLam1 i.type (e.lift.lift.factors ds rest))
    let pf := mkApp7 (e.A ``L.delta_sum) (qExpr q) i.type i.fin j.type j.fin slot ctx
    e.trans iso.toEqn ⟨iso.rhs, e.val q (e.body dst), some pf⟩ }

def vac (m : Mono) (x : Extract) (card : Card) : Move :=
  let rest := m.substFactors .param x.ren
  let mid : Mono := ⟨x.dom, rest⟩
  let (scale, fs) := match card.value with
    | .inl n => (n, rest)
    | .inr atom => (1, Factors.cons atom rest)
  let dst : Mono := ⟨x.remain, fs⟩
  {target := dst, scale, prove := fun e q =>
    let body := e.lift.factors (Env.unpack m.dom (.bvar 0)) m.factors
    let iso := e.reindex q m mid (some x.order) ⟨.rfl body, false⟩
    let i := e.sorts[x.s]!.asIx!
    let b := e.body ⟨x.remain, rest⟩
    let r := q * scale
    let pf := match card.value with
      | .inl n =>
        let a := mkApp5 (e.A ``L.vacuous_q) (qExpr q) i.type i.fin (qExpr n) card.proof
        mkApp2 (b.args a) (qExpr r) ttPf
      | .inr atom =>
        b.args (mkApp5 (e.A ``L.vacuous) (qExpr q) i.type i.fin (e.atom #[] atom) card.proof)
    e.trans iso.toEqn ⟨iso.rhs, e.val r (e.body dst), some pf⟩ }

/-- Choose a local simplification. Free rewrites strictly decrease the
multiset of atom arguments in a size-lex order. They help confluence, e.g.
on `∑ i, δ i j * δ i k * x i`. We don't promise confluence when compound
index terms or specialized symmetries are involved. -/
def move? (p : Problem) (m : Mono) (sorts : Array SortId) (atoms : Array Atom) :
    Option Move := Id.run do
  let mut mask := 0
  for i in [:atoms.size] do
    let a := atoms[i]!
    mask := mask ||| a.mask
    let ⟨.delta s, [x, y]⟩ := a | continue
    if x == y then return some (deltaRefl m (focus atoms i s x y false))
    if let .dummy d := x then
      if !y.mask.testBit d then
        return some (elim m (focus atoms i s x y false) (extract sorts d))
    if let .dummy d := y then
      if !x.mask.testBit d then
        return some (elim m (focus atoms i s y x true) (extract sorts d))
    if a.mask == 0 then
      let f := if ((compare x.size y.size).then (compare x y)) == .lt
        then focus atoms i s y x true else focus atoms i s x y false
      if let some mv := deltaRw? m f then return some mv
  for d in [:sorts.size] do
    if !mask.testBit d then return some (vac m (extract sorts d) p.cards[sorts[d]!]!.get!)
  return none

def Move.andThen (x : Move) (n : Normal) : Normal where
  rhs? := n.rhs?
  scale := x.scale * n.scale
  prove e q := withIncRecDepth do
    checkSystem "tens_ring (simplification)"
    return e.trans (x.prove e q) (← n.prove e (q * x.scale))

end Simplify

partial def normalize (m : Mono) : SolveM Normal := withIncRecDepth do
  checkSystem "tens_ring"
  let atoms := m.atoms
  for a in atoms do checkIndices a.args
  if let some n := (← get).normals[m]? then return n
  let sorts := m.dom.sorts
  if sorts.size + atoms.size > maxSize then
    throwError "tens_ring: monomial too large; check rewrite orientation"
  let n ← if let some x := Simplify.move? (← read) m sorts atoms then do
      pure (x.andThen (← normalize x.target))
    else Canon.finalForm m sorts atoms
  modify fun s => {s with normals := s.normals.insert m n}
  return n

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing
