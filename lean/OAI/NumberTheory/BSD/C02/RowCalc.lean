module

public import OAI.NumberTheory.BSD.C02.RowCalc.Sound
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Util.CollectLevelMVars
public meta import Lean.Util.CollectFVars

/-!
# Row calculation tactic

See `rowcalc` and examples at end of file. Soundness lemmas: `RowCalc/Sound`.

This is an ordinary proof-producing tactic. It works directly with Exprs and the known
signatures (constants in Mat, Duo, Walk, etc.; argument order matters). As usual, use on
well-formed goals; its results are checked by the kernel.
-/

public theorem OAI.NumberTheory.BSD.C02.RowCalc.of_transpose
    {I : Type*} {K : Type} [Field K] {a : OAI.NumberTheory.BSD.C02.Atmos I K} {A B : OAI.NumberTheory.BSD.C02.Row I}
    {m n : OAI.NumberTheory.BSD.C02.Mat a B A} (h : m.transpose = n.transpose) : m = n :=
  congrArg OAI.NumberTheory.BSD.C02.Mat.transpose h

namespace OAI.NumberTheory.BSD.C02.RowCalc.Tactic

public meta section

open Lean Meta

/-! ## Utilities -/

def lam (d b : Expr) := Lean.mkLambda `x .default d b
def abstract1 (d x b : Expr) := lam d (b.abstract #[x])
def prod (a b : Expr) := mkApp2 (mkConst ``Prod [0,0]) a b
def fst (a b v : Expr) := mkApp3 (mkConst ``Prod.fst [0,0]) a b v
def snd (a b v : Expr) := mkApp3 (mkConst ``Prod.snd [0,0]) a b v

/-- Defeq in a fresh-depth computation; no postponing levels. -/
def same (x y : Expr) : MetaM Bool :=
  if x == y then pure true else checkpointDefEq (isDefEq x y) (mayPostpone := false)

@[inline] def deeper {m : Type → Type} {α : Type} [Monad m] [MonadControlT CoreM m]
    (x : m α) : m α :=
  controlAt CoreM fun run => do
    Lean.Core.checkSystem "rowcalc"
    withIncRecDepth (run x)

structure Scalars where
  K : Expr
  inst : Expr

def Scalars.rule (s : Scalars) (name : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp2 (mkConst name) s.K s.inst) args

def Scalars.zero (s : Scalars) := mkApp (mkConst ``Tree.zero) s.K
def Scalars.done (s : Scalars) (x : Expr) := mkApp2 (mkConst ``Tree.done) s.K x
def Scalars.add (s : Scalars) (a b : Expr) := mkApp3 (mkConst ``Tree.add) s.K a b
def Scalars.bind (s : Scalars) (A h w k : Expr) :=
  mkApp5 (mkConst ``Tree.bind) s.K A h w k

/-! ## Reify a matrix expression to a pair of programs

Recognize primitives at the head, after weak head reduction if needed (in particular this
reduces projections of changes, and so makes change operations transparent for free).
Respect `irreducible` at default transparency.

We use the `Mat` signature and `Duo` signatures directly. For overloaded operations check
the argument types and that we have the right operation. For the non-overloaded primitives
the Duo signatures and Mat signatures line up directly: except for scalar and perm,
the same arguments in the same order, then child duos in argument order.
-/

structure MatTy extends Scalars where
  u : Level
  I : Expr
  a : Expr
  src : Expr
  tgt : Expr

def MatTy.params (t : MatTy) : Array Expr := #[t.I, t.K, t.inst, t.a]
def MatTy.args (t : MatTy) : Array Expr := t.params ++ #[t.src, t.tgt]
def MatTy.const (t : MatTy) (name : Name) : Expr := mkAppN (mkConst name [t.u]) t.args

def matTy? (type : Expr) (changeType := false) : Option MatTy := do
  let .const n [u] := type.getAppFn | none
  guard (n == if changeType then ``Change else ``Mat)
  let #[I, K, inst, a, X, Y] := type.getAppArgs | none
  let (src,tgt) := if changeType then (X,Y) else (Y,X)
  return { u, I, K, inst, a, src, tgt }

-- Expressions are closed in the ambient local context (no loose bvars) except when
-- explicitly building under binders (see e.g. Ctx.plug below).
structure Rule where
  /-- Partial application of a duo operation, expecting duos for the given children. -/
  fn : Expr
  children : Array Expr

def direct? (e : Expr) : Option Rule := do
  let .const nm lvls := e.getAppFn | none
  let a := e.getAppArgs
  let go (name : Name) (n : Nat) : Option Rule :=
    some ⟨mkAppN (mkConst name lvls) a, a.extract (a.size - n)⟩
  match nm with
  | ``Mat.pair => go ``Duo.pair 2
  | ``Mat.copair => go ``Duo.copair 2
  | ``Mat.block => go ``Duo.block 2
  | ``Mat.kron => go ``Duo.kron 2
  | ``Mat.transpose => go ``Duo.transpose 1
  | ``Mat.inl => go ``Duo.inl 0
  | ``Mat.inr => go ``Duo.inr 0
  | ``Mat.fst => go ``Duo.fst 0
  | ``Mat.snd => go ``Duo.snd 0
  | ``Mat.perm =>
    let #[I, K, inst, A, B, atm, iso] := a | none
    return ⟨mkAppN (mkConst ``Duo.perm lvls) #[I, K, inst, atm, A, B, iso], #[]⟩
  | ``Mat.scalar =>
    let #[I, K, inst, atm, c, z, A, h] := a | none
    return ⟨mkAppN (mkConst ``Duo.scalar lvls) #[I, K, inst, atm, A, c, z, h], #[]⟩
  | _ => none

inductive Op where
  | zero
  | one
  | num
  | unary (rule : Name)
  | binary (rule : Name)
  | mul
  | smul

def op? (e : Expr) : Option Op := do
  let n ← e.getAppFn.constName?
  match n, e.getAppNumArgs with
  | ``OfNat.ofNat, 3 => return .num
  | ``Zero.zero, 2 => return .zero
  | ``One.one, 2 => return .one
  | ``Neg.neg, 3 => return .unary ``Duo.neg
  | ``Add.add, 4 | ``HAdd.hAdd, 6 => return .binary ``Duo.add
  | ``Sub.sub, 4 | ``HSub.hSub, 6 => return .binary ``Duo.sub
  | ``Mul.mul, 4 | ``HMul.hMul, 6 => return .mul
  | ``SMul.smul, 5 | ``HSMul.hSMul, 6 => return .smul
  | _, _ => none

/--
`baseFn` is a well-typed partial application of a duo operation. Apply it to candidate
arguments and check; then the final (`children`) operands run at the end. The remaining
arguments are the duos for those operands by the operator signatures.
-/
def checkRule (expected baseFn : Expr) (more : Array (Option Expr)) (children : Array Expr) :
    OptionT MetaM Rule := do
  let baseTy ← inferType baseFn
  let mut args := #[]
  let mut ty := baseTy
  for arg in more ++ (children.map some) do
    let .forallE _ d body _ := ty | failure
    let want := d.instantiateRev args
    let x ← match arg with
      | some x => pure x
      | none => OptionT.mk (synthInstance? want)
    guard (← same want (← inferType x))
    args := args.push x
    ty := body
  -- The remaining binders of this duo operation are duos for 'children'; result type
  -- does not depend on them. E.g. for 'add' we now have
  -- Duo x → Duo y → Duo (x+y) with the canonical Mat addition instance. Compare the full
  -- result type Duo (x+y), including params, with the expected Duo of the input expression.
  let result := (ty.instantiateRev args).getForallBody
  guard (!result.hasLooseBVars)
  guard (← same result expected)
  return ⟨mkAppN baseFn args, children⟩

def overloaded (t : MatTy) (e : Expr) : OptionT MetaM Rule := do
  let some tag := op? e | failure
  let expected := mkApp (t.const ``Duo) e
  let zero := checkRule expected (t.const ``Duo.zero) #[] #[]
  let one := checkRule expected
    (mkAppN (mkConst ``Duo.one [t.u]) (t.params.push t.src)) #[] #[]
  let y := e.appArg!
  let x := e.appFn!.appArg!
  match tag with
  | .zero => zero
  | .one => one
  | .num =>
      match x with
      | .lit (.natVal 0) => zero
      | .lit (.natVal 1) => one
      | _ => failure
  | .unary rule => checkRule expected (t.const rule) #[] #[y]
  | .binary rule => checkRule expected (t.const rule) #[] #[x,y]
  | .mul =>
      let some t' := matTy? (← whnf (← inferType x)) | failure
      checkRule expected (mkAppN (mkConst ``Duo.mul [t.u]) (t.params.push t.src))
        #[some t'.src, some t.tgt] #[x,y]
  | .smul =>
      guard (← same (← inferType x) (mkConst ``Rat))
      checkRule expected (t.const ``Duo.smul) #[none, none, some x] #[y]

def rule (m : Expr) : MetaM Rule := do
  let e ← whnfHeadPred m fun e => pure ((direct? e).isNone && (op? e).isNone)
  if let some r := direct? e then return r
  let some t := matTy? (← whnf (← inferType m))
    | throwError "rowcalc: expected Mat type"
  if (op? e).isSome then
    if let some r ← (overloaded t e).run then return r
  return ⟨mkApp (t.const ``Duo.atom) m, #[]⟩

partial def reify (depth : Nat) (m : Expr) :
    StateT (Std.HashMap Expr (Expr × Nat)) MetaM (Expr × Nat) := do
  if let some res := (← get)[m]? then return res
  deeper do
    if depth >= 256 then throwError "rowcalc: matrix expression too deep"
    let r ← rule m
    let kids ← r.children.mapM (reify (depth+1))
    let size := kids.foldl (fun acc p => acc + p.2) 1
    if size > 256 then throwError "rowcalc: matrix expression too big"
    let res := (mkAppN r.fn (kids.map Prod.fst), size)
    modify (·.insert m res)
    return res

/-! ## Label case splits -/

structure Cut where
  A : Expr
  L : Expr
  R : Expr
  split : Expr

def Cut.fn (c : Cut) (name : Name) :=
  mkApp4 (mkConst name) c.A c.L c.R c.split

partial def cutAux? (a : Expr) :
    StateT (Std.HashSet Expr) MetaM (Option Cut) := deeper do
  if (← get).contains a then return none
  let e ← whnf a
  if e.isAppOfArity ``Sum 2 then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    return some ⟨a, x, y, mkApp2 (mkConst ``Split.base) x y⟩
  if e.isAppOfArity ``Prod 2 then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    if let some c ← cutAux? x then
      return some ⟨a, prod c.L y, prod c.R y, mkApp (c.fn ``Split.prod) y⟩
    if let some c ← cutAux? y then
      return some ⟨a, prod x c.L, prod x c.R, mkApp (c.fn ``Split.prod') x⟩
  modify (·.insert a)
  return none

/-- Find an equivalence to a sum by peeling the first sum (possibly under products). -/
def cut? (a : Expr) : MetaM (Option Cut) := (cutAux? a).run' {}

/-! ## Traverse a scalar pair

Given test input x and continuation k, generate two walks (lhs forward, rhs backwards).
Collect the signed monomials in traversal order. If they balance (the next phase of the
algorithm), we get a ledger giving the accumulator values and, for each leaf, the proof that
its monomial accounts for the change at that step; the walks then produce the scalar equality.
-/

structure Ctx where
  -- Frame (bind spine and weights)
  Γ : Expr
  frame : Expr
  -- Also record the same reach-in operation meta-side to build the monomial leaves
  -- (as literal bind chains). Given a tree-builder under those binders (callback
  -- passing the Expr for the tuple, with de Bruijn indices for the bound variables),
  -- wrap bind nodes around it. For body k, plug (fun z => k(z)) represents Frame.plug k.
  plug : (Expr → Expr) → Expr
  depth : Nat

def Ctx.empty (s : Scalars) : Ctx :=
  { Γ := mkConst ``Unit
    frame := s.rule ``Frame.empty #[]
    plug := fun k => k (mkConst ``Unit.unit)
    depth := 0 }

def Ctx.grow (f : Ctx) (s : Scalars) (A h w : Expr) : Ctx :=
  { Γ := prod f.Γ A
    frame := s.rule ``Frame.grow #[f.Γ, f.frame, A, h, w]
    plug := fun k => f.plug fun z =>
      let zx := mkApp4 (mkConst ``Prod.mk [0,0]) f.Γ A (z.liftLooseBVars 0 1) (mkBVar 0)
      s.bind A h (mkApp w z) (lam A (k zx))
    depth := f.depth + 1 }

inductive Head where
  | done (x : Expr)
  | zero
  | add (p q : Expr)
  | neg (p : Expr)
  | bind (A h w k : Expr)
  | stuck

/-- Input: function Γ → Tree. Return head constructor, fields as functions of Γ. -/
def head (Γ e : Expr) : MetaM Head :=
  withLocalDeclD `z Γ fun z => do
    let body ← whnf (mkApp e z)
    let close := abstract1 Γ z
    match body.getAppFnArgs with
    | (``Tree.done, #[_,x]) => return .done (close x)
    | (``Tree.zero, _) => return .zero
    | (``Tree.add, #[_,p,q]) => return .add (close p) (close q)
    | (``Tree.neg, #[_,p]) => return .neg (close p)
    | (``Tree.bind, #[_,A,h,w,k]) =>
      if A.containsFVar z.fvarId! || h.containsFVar z.fvarId! then return .stuck
      return .bind A h (close w) (close k)
    | _ => return .stuck

-- Represents a literal Tree expression with canonical shape. Recursively:
-- depth=0: done x; depth=n+1: bind A h w (fun x => <depth n>).
-- This invariant is also used in the alignment code.
structure Monomial where
  depth : Nat
  term : Expr
  positive : Bool
  deriving Inhabited

-- One state for each boundary index (0..N), and one proof per leaf index i (0..N-1) of
-- Step leaf.term states[i] states[i+1] if positive, states switched if negative.
structure Ledger where
  states : Array Expr
  proofs : Array Expr

def Ledger.get (b : Ledger) (i : Nat) := b.states[i]!

structure Trail where
  src : Nat
  tgt : Nat
  pf : Ledger → Expr
  deriving Inhabited

-- Meter traversal to discourage huge certificates.
abbrev Search := StateT Nat MetaM

def spend (n : Nat) : Search Unit := do
  if (← get) < n then throwError "rowcalc: traversal too big"
  modify (· - n)

abbrev Explore := StateT (Array Monomial) (OptionT Search)

def both (fn : Expr) (positive : Bool) (L R : Unit → Explore Trail) : Explore Trail := do
  let (l,r) ← if positive then do
    pure (← L (), ← R ())
  else do
    let r ← R ()
    pure (← L (), r)
  return ⟨l.src, r.tgt, fun b =>
    mkApp5 fn (b.get l.src) (b.get l.tgt) (b.get r.tgt) (l.pf b) (r.pf b)⟩

-- `e`: body at the hole, Γ → Tree. Append leaves to traversal (Explore's array).
-- Return Trail builder: given a ledger for the whole traversal, a proof of
-- Walk frame e states[src] states[tgt]; src,tgt are starting and ending indices for
-- a positive walk, ending and starting indices for a negative walk.
partial def walk (s : Scalars) (splits : Bool) (f : Ctx) (positive : Bool) (e : Expr) :
    Explore Trail := deeper do
  let G := f.Γ
  let F := f.frame
  spend 1
  match ← head G e with
  | .done x =>
    spend (4 + f.depth * (f.depth+1) / 4)
    let term := f.plug (fun z => s.done (mkApp x z))
    let i := (← get).size
    modify (·.push ⟨f.depth, term, positive⟩)
    let (l,r) := if positive then (i,i+1) else (i+1,i)
    return ⟨l,r, fun b =>
      s.rule ``Walk.done #[G, F, x, b.get l, b.get r, b.proofs[i]!]⟩
  | .zero =>
    let i := (← get).size
    return ⟨i,i, fun b => s.rule ``Walk.zero #[G, F, b.get i]⟩
  | .add p q =>
    both (s.rule ``Walk.add #[G, F, p, q]) positive
      (fun _ => walk s splits f positive p) (fun _ => walk s splits f positive q)
  | .neg p =>
    let c ← walk s splits f (!positive) p
    return ⟨c.tgt, c.src, fun b =>
      s.rule ``Walk.neg #[G, F, p, b.get c.tgt, b.get c.src, c.pf b]⟩
  | .bind A h w k =>
    let cut : Option Cut ← if splits then liftM (m:=MetaM) (cut? A) else pure none
    match cut with
    | none =>
      let g := f.grow s A h w
      let z := mkBVar 0
      let child := lam g.Γ (mkApp2 k (fst G A z) (snd G A z))
      let c ← walk s splits g positive child
      return ⟨c.src, c.tgt, fun b =>
        s.rule ``Walk.bind #[G, F, A, h, w, k, b.get c.src, b.get c.tgt, c.pf b]⟩
    | some sp =>
      let child (B fin inj : Expr) :=
        let body (u : Expr) := lam B (mkApp2 u (mkBVar 1) (mkApp inj (mkBVar 0)))
        lam G (s.bind B (mkApp fin h) (body w) (body k))
      let left := child sp.L (sp.fn ``Split.finL) (sp.fn ``Split.left)
      let right := child sp.R (sp.fn ``Split.finR) (sp.fn ``Split.right)
      both (s.rule ``Walk.split #[G, F, A, h, w, k, sp.L, sp.R, sp.split]) positive
        (fun _ => walk s splits f positive left) (fun _ => walk s splits f positive right)
  | .stuck => failure

/-! ## Pairing

Align two bind chains up to permutation. For each weight in turn, look for a defeq
match in the other chain (weight as a function of the given bound label; it can depend
on earlier labels). Pull it to the front, then recurse on continuations. Backtrack for
ambiguous matches.
-/

/-- Locate a matching weight at position j, bubble to front.
Returns (k', proof of Eqv (bind B v k') t). -/
partial def pull? (s : Scalars) (B g v t : Expr) (j : Nat) :
    MetaM (Option (Expr × Expr)) := deeper do
  let #[_,A,h,w,k] := t.getAppArgs | return none
  if j == 0 then
    unless (← same A B) && (← same w v) do return none
    return some (k, s.rule ``Eqv.refl #[t])
  withLocalDeclD `x A fun x => do
    let some (k',pf) ← pull? s B g v (mkApp k x).headBeta (j-1) | return none
    let l := abstract1 A x k'
    let pf := abstract1 A x pf
    -- out y := bind A h w (fun x => l x y)
    -- l is literally a lambda of two args with body in canonical monomial shape;
    -- head beta the application to x,y here to preserve that shape.
    let out := lam B (s.bind A h w (lam A (mkApp2 l (mkBVar 0) (mkBVar 1)).headBeta))
    return some (out, s.rule ``Eqv.pull #[A,h,w,k,B,g,v,l,pf])

-- On monomials t, u of depth d. On success returns a proof of Eqv t u.
partial def align? (s : Scalars) (d : Nat) (t u : Expr) : MetaM (Option Expr) := deeper do
  if d == 0 then
    if ← same t.appArg! u.appArg! then return some (s.rule ``Eqv.refl #[t])
    return none
  let #[_,A,h,w,k] := t.getAppArgs | return none
  for j in [:d] do
    if let some (l, pf) ← pull? s A h w u j then
      let inner ← withLocalDeclD `x A fun x => do
        let r ← align? s (d-1) (mkApp k x).headBeta (mkApp l x).headBeta
        return r.map (abstract1 A x)
      if let some p := inner then
        let p := s.rule ``Eqv.bind #[A,h,w,k,l,p]
        if j == 0 then return some p
        return some (s.rule ``Eqv.trans #[t, s.bind A h w l, u, p, pf])
  return none

/-! ## Assemble ledger

One cell per matched pair. Cell switches from 0 to representative on positive contribution
and back on negative (initialize with representative if negative comes first). We use the
positive term as representative. Proofs of Step are always oriented 0-to-representative on
that cell.

All cells form a binary tree; each update rebuilds and certifies the path to that cell.
-/

structure Ticket where
  cell : Nat
  write : Expr
  step : Expr
  deriving Inhabited

def takeMatch (s : Scalars) (ms : Array Monomial) (p : Monomial) (js : List Nat) :
    MetaM (Option (Nat × Expr × List Nat)) := do
  let mut rest := js
  let mut acc := []
  for j in js do
    rest := rest.tail
    let m := ms[j]!
    if m.depth == p.depth then
      if let some pf ← align? s m.depth m.term p.term then
        return some (j, pf, acc.reverse ++ rest)
    acc := j :: acc
  return none

def pairUp (s : Scalars) (ms : Array Monomial) :
    MetaM (Option (Array Ticket × Array Expr)) := do
  let (ps, ns) := (List.range ms.size).partition (fun i => ms[i]!.positive)
  if ps.length != ns.length then return none
  let mut tickets := Array.replicate ms.size default
  let mut cells := #[]
  let mut js := ns.reverse
  for i in ps do
    let some (j, pf, rest) ← takeMatch s ms ms[i]! js | return none
    js := rest
    let m := ms[i]!.term
    let up := s.rule ``Step.start #[m, m, s.rule ``Eqv.refl #[m]]
    let down := s.rule ``Step.start #[ms[j]!.term, m, pf]
    tickets := tickets.set! i ⟨cells.size, m, up⟩
    tickets := tickets.set! j ⟨cells.size, s.zero, down⟩
    cells := cells.push (if i < j then s.zero else m)
  return some (tickets, cells)

partial def initial (s : Scalars) (cells : Array Expr) (lo n : Nat) : Expr :=
  if n == 0 then s.zero
  else if n == 1 then cells[lo]!
  else
    let d := n/2
    s.add (initial s cells lo d) (initial s cells (lo+d) (n-d))

-- On an interval of n cells. Updating offset i<n: replace leaf (ticket gives new value
-- and Step proof for the leaf); return new tree and Step proof on this whole interval.
partial def update (s : Scalars) (m : Monomial) (t : Ticket) (acc : Expr) (n i : Nat) :
    Expr × Expr :=
  if n ≤ 1 then (t.write, t.step)
  else
    let l := acc.appFn!.appArg!
    let r := acc.appArg!
    let compose (name : Name) (a a' b h : Expr) :=
      let (x,y) := if m.positive then (a,a') else (a',a)
      s.rule name #[m.term, x, y, b, h]
    let d := n/2
    if i < d then
      let (l',h) := update s m t l d i
      (s.add l' r, compose ``Step.left l l' r h)
    else
      let (r',h) := update s m t r (n-d) (i-d)
      (s.add l r', compose ``Step.right r r' l h)

def ledger? (s : Scalars) (ms : Array Monomial) : MetaM (Option Ledger) := do
  let some (tickets,cells) ← pairUp s ms | return none
  let mut acc := initial s cells 0 cells.size
  let mut states := #[acc]
  let mut proofs := #[]
  for m in ms, t in tickets do
    let (b,pf) := update s m t acc cells.size t.cell
    states := states.push b
    proofs := proofs.push pf
    acc := b
  return some ⟨states,proofs⟩

/-- Attempt to prove Eqv l r by constructing two walks between the same two states. -/
def attempt (s : Scalars) (l r : Expr) (splits : Bool) : Search (Option Expr) := do
  let f := Ctx.empty s
  let some (a,ms) ← ((walk s splits f true (lam f.Γ l)).run #[]).run | return none
  let some (b,ms) ← ((walk s splits f false (lam f.Γ r)).run ms).run | return none
  let some d ← ledger? s ms | return none
  return some (s.rule ``Walk.finish #[l, r, d.get a.src, d.get a.tgt, a.pf d, b.pf d])

/-! ## Solver -/

/-- Prove ∀ x, Eqv (l x) (r x). Try without splits, then split inputs, then bind domains. -/
partial def prove (s : Scalars) (A l r : Expr) : Search Expr := deeper do
  let run (splits : Bool) :=
    withLocalDeclD `x A fun x => do
      let pf ← attempt s (mkApp l x) (mkApp r x) splits
      return pf.map (abstract1 A x)
  if let some p ← run false then return p
  if let some c ← cut? A then
    let child (B inj : Expr) :=
      let sub (u : Expr) := lam B (mkApp u (mkApp inj (mkBVar 0)))
      prove s B (sub l) (sub r)
    let hl ← child c.L (c.fn ``Split.left)
    let hr ← child c.R (c.fn ``Split.right)
    let P := lam A (s.rule ``Eqv #[mkApp l (mkBVar 0), mkApp r (mkBVar 0)])
    return mkApp3 (c.fn ``Split.cover) P hl hr
  if let some p ← run true then return p
  throwError "rowcalc: could not match the two sides"

/-- Compile the programs, set up a scalar comparison under a telescope and apply soundness. -/
def solveMat (t : MatTy) (m n : Expr) : MetaM Expr := do
  let ((pm,_),cache) ← (reify 0 m).run {}
  let ((pn,_),_) ← (reify 0 n).run cache
  let p := mkApp2 (t.const ``Duo.fwd) m pm
  let q := mkApp2 (t.const ``Duo.fwd) n pn
  let pf ← withLocalDeclD `i t.I fun i => do
    let dom (A : Expr) := mkApp (mkConst ``Slot.carrier) (mkApp A i)
    let kTy := Lean.mkForall `y .default (dom t.tgt) t.K
    withLocalDeclD `k kTy fun k => do
      let test := t.const ``Program.test
      let h ← (prove t.toScalars (dom t.src)
        (mkApp4 test m p i k)
        (mkApp4 test n q i k)).run' 8192
      return abstract1 t.I i (abstract1 kTy k h)
  return mkApp5 (t.const ``Program.sound) m n p q pf

def solveEq (target : Expr) : MetaM Expr := do
  let some (type,m,n) := (← whnf target).eq?
    | throwError "rowcalc: expected an equality"
  let type ← whnf type
  if let some t := matTy? type then
    return ← solveMat t m n
  if let some t := matTy? type true then
    let hom := t.const ``Change.hom
    let pf ← solveMat t (mkApp hom m) (mkApp hom n)
    return mkApp3 (t.const ``Change.ext) m n pf
  throwError "rowcalc: expected Mat or Change"

def solve (g : MVarId) : MetaM Unit := g.withContext do
  let target ← instantiateMVars (← g.getType)
  if target.hasExprMVar then throwError "rowcalc: goal contains metavariables"
  let before ← getMCtx
  let pf ← withNewMCtxDepth <| withConfig (fun _ => {}) do
    let p ← solveEq target
    unless ← processPostponed (mayPostpone := false) do
      throwError "rowcalc: postponed constraints"
    let p ← instantiateMVars p
    let lctx ← getLCtx
    unless !p.hasLooseBVars && (collectFVars {} p).fvarIds.all lctx.contains do
      throwError "rowcalc: internal scope error"
    unless !p.hasExprMVar && (collectLevelMVars {} p).result.all
        (fun id => (before.findLevelDecl? id).isSome) do
      throwError "rowcalc: metavariables in proof"
    return p
  if ← g.isAssignedOrDelayedAssigned then throwError "rowcalc: goal already assigned"
  unless ← g.checkedAssign pf do throwError "rowcalc: could not assign goal"

open Lean.Elab.Tactic

/-- Prove a row matrix identity by continuation-passing calculation.

* Expects an equality in `Mat`, or `Change` (reduced to equality of forward maps).
* Intended for coherence calculations with `0`, `1`, `*`, `+`, `-`, `kron`, `pair`, `copair`,
  `block`, `inl`, `inr`, `fst`, `snd`, `transpose`, `perm` (structural isos), `scalar`, `ℚ` smul.
  Unfolds to get to these operations (including reducing projections of changes made out
  of such operations; default transparency). So e.g. you can combine direct-sum block matrix
  calculations with monoidality and naturality identities for tensor products, with
  structural reindexing to distribute products over sums, etc.
* See the file for examples. To try in reverse, `apply RowCalc.of_transpose; rowcalc`.

Limitations:
* No use of hypotheses; treats unknown matrices as atoms. Does not cancel the hom and inv
  of an unknown change (use separate steps for that). Does not simplify scalars (just
  shuffles scalar factors); for ℚ smul, have `CharZero`/`Air` available to typeclass search.
* Permutations are interpreted computationally — up to defeq after case splits on labels.
  Can get stuck on non-structural permutations (e.g. unknown functions into sum types);
  consider generalizing a permutation matrix to an atom first.
* Requires metavariable-free input (some tolerance for universe metavariables), with
  appropriate defs exposed. As usual can be sensitive to defeq/unfolding issues or costs.
* For moderate-size calculations only. Uses distributive expansion and case splits (can be
  exponential) and permutation search. There are soft size limits on matrix syntax after
  expansion and on traversal of scalar trees, but not hard resource limits. Avoid e.g.
  long products of nontrivial factors, deeply nested expressions or permutations, or
  very large sum/product shapes. If calls are expensive or hit limits, consider introducing
  abstractions or breaking up the proof.
-/
elab "rowcalc" : tactic => liftMetaFinishingTactic solve

end
end OAI.NumberTheory.BSD.C02.RowCalc.Tactic

/-! ## `rowcalc` examples -/

namespace OAI.NumberTheory.BSD.C02
universe u
variable {I : Type u} {K : Type} [Field K] {a : Atmos I K} {A B C D E F : Row I}
open Mat Row

example (x : Mat a B A) (y : Mat a C B) (z : Mat a D C) :
    z * -y * x + z * (y*x) = 0 := by rowcalc

example : block (1 : Mat a A A) (1 : Mat a B B) = 1 := by rowcalc

example (x : Mat a (A+B) C) :
    (inl a A B * fst a A B) * x + (inr a A B * snd a A B) * x = x := by rowcalc

example (g : Change a A B) (h : Change a C D) :
    (g.sum h).transpose.symm = g.symm.transpose.sum h.transpose.symm := by rowcalc

example (x : Mat a E C) (y : Mat a F D)
    (z : Mat a C A) (t : Mat a D B) :
    x.kron y * z.kron t = (x*z).kron (y*t) := by rowcalc

example (x : Mat a B 1) :
    perm a (prodComm B B) * x.kron x = x.kron x := by rowcalc

example [CharZero K] [a.Air] (q : ℚ) (s : ℝ) (x : Mat a B A) :
    (Change.token a B s).hom * (q • x) = q • (x * (Change.token a A s).hom) := by rowcalc

example (x : Mat a B A) (y : Mat a D C) :
    perm a ((prodAssoc B 1 D).trans ((Iso.refl B).prod (unitProd D))) *
      (x.kron (1 : Mat a 1 1)).kron y =
       x.kron y * perm a ((prodUnit A).prod (Iso.refl C)) := by rowcalc

example (x : Mat a B A) (y : Mat a C A) (z : Mat a D E) :
    (z.transpose.kron (x.transpose.copair y.transpose)).transpose =
      perm a (prodSum D B C).symm * (z.kron x).pair (z.kron y) := by rowcalc

-- The unknown permutation could block evaluation of a case split.
-- Here transposing puts it last.
example (e : Iso A (B+C)) :
    (inl a B C * fst a B C + inr a B C * snd a B C) * perm a e =
      perm a e := by
  apply RowCalc.of_transpose
  rowcalc

end OAI.NumberTheory.BSD.C02
