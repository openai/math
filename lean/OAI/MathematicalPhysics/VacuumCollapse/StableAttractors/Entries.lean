module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries.Basis

/-!
# Entries tactic

Concrete coordinate polynomial identities over ℝ.

An evaluator which short-circuits at zeros (for sparse tensors) computes the
polynomial for an expression of real type, building a proof as it goes. It sees
through linear algebra operations on concrete-index vectors and matrices. It can
also use user-supplied equations as definitions of otherwise atomic components.
The driver (`walk`) goes over hypotheses and goals, splitting components and
finite cases and applying the evaluator. `.Basis` has the polynomial engine
including reduction modulo previously given relations.

Builds proof terms directly. Uses definitional equality (sometimes structural
or known reductions rather than asking `isDefEq`), subject as usual to the final
kernel check. Intended for modest computations on standard mathematical objects.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries

set_option autoImplicit false

/-! ## Lazy scalar evaluator -/

meta section

open Lean Meta Std

/-- Default delta heads. -/
public def defaultDelta : NameSet :=
  [``X.tail, ``X.cons, ``Mat.one, ``Mat.mm, ``Mat.mv, ``Mat.tp, ``Mat.tr,
   ``Mat.bil, ``Mat.pull, ``Mat.det, ``Mat.trace, ``Mat.pair, ``Mat.toMatrix,
   ``Matrix.vecCons, ``Matrix.submatrix, ``Matrix.transpose, ``Matrix.mulVec,
   ``Matrix.vecMul, ``Matrix.diagonal, ``dotProduct, ``Fin.tail,
   ``id, ``Function.comp, ``Function.uncurry, ``Prod.fst, ``Prod.snd,
   ``Subtype.val].foldl (·.insert ·) {}

public structure Config where
  delta : NameSet := defaultDelta
  stop : NameSet := {}
  zeta : Bool := false
  /-- Use default transparency for atom argument defeq tests (usually: instances). -/
  deep : Bool := false
  /-- Max index size for sums, goals and facts. -/
  limit : Nat := 32

open Qq
open Price (realE zeroE oneE yesE)

def addE : Expr := q((HAdd.hAdd : ℝ → ℝ → ℝ))
def subE : Expr := q((HSub.hSub : ℝ → ℝ → ℝ))
def mulE : Expr := q((HMul.hMul : ℝ → ℝ → ℝ))
def divE : Expr := q((HDiv.hDiv : ℝ → ℝ → ℝ))
def powE : Expr := q((HPow.hPow : ℝ → ℕ → ℝ))
def negE : Expr := q((Neg.neg : ℝ → ℝ))
def invE : Expr := q((Inv.inv : ℝ → ℝ))
def castE : Expr := q((Nat.cast : ℕ → ℝ))

abbrev lit := mkRawNatLit

def idx (n i : Nat) : Expr :=
  match n with
  | 2 => (#[q((0 : Fin 2)), q((1 : Fin 2))] : Array Expr)[i]!
  | 3 => (#[q((0 : Fin 3)), q((1 : Fin 3)), q((2 : Fin 3))] : Array Expr)[i]!
  | 4 => (#[q((0 : Fin 4)), q((1 : Fin 4)), q((2 : Fin 4)), q((3 : Fin 4))] : Array Expr)[i]!
  | _ => mkApp3 (mkConst ``K.ix) (lit n) (lit i) yesE

inductive Dom
  | fin (n : Nat)
  | bool
  | sym (base : Expr)
  | other
  deriving Inhabited

/-- One-step view of a real scalar:
* `delta` for definitional equality, `rewrite` supplied with equality proof.
* `sum`: optimized expansion (the lemma transports a certificate on `body`).
* `atom`: try a stored rule, otherwise opaque.
Apply view lazily. Cache final certificates. -/
inductive V
  | delta (x : Expr)
  | rewrite (x pf : Expr)
  | plus (x y : Expr)
  | times (x y : Expr)
  | sub (x y : Expr)
  | neg (x : Expr)
  | div (x y : Expr)
  | inv (x : Expr)
  | pow (x : Expr) (n : Nat)
  | zero
  | one
  | cast (n : Nat)
  | sum (lem : Name) (f body : Expr)
  | atom
  deriving Inhabited

inductive Op
  | unary (sym : Expr) (k : Expr → V)
  | binary (sym : Expr) (k : Expr → Expr → V) (scalar : Bool := false)
  | pow
  deriving Inhabited

structure Rule where
  left : Expr
  right : Expr
  pf : Expr
  deriving Inhabited

structure EState where
  cfg : Config
  eval : Cache Expr (Option Cert)
  rules : Cache Expr Rule
  dom : Cache Expr Dom
  nat : Cache Expr (Option Nat)
  ok : Cache (Expr × Nat) Bool
  dc : Cache Expr (Option (Bool × Expr))
  -- Canonicalization by interning atomic applications bottom up, using
  -- a trie with a small defeq search per edge.
  canon : Cache Expr Expr
  args : Cache Expr (List Expr)
  deq : Cache (Expr × Expr) Bool

def EState.new (cfg : Config) : BaseIO EState := do
  return {
    cfg
    eval := ← IO.mkRef {}, rules := ← IO.mkRef {}, dom := ← IO.mkRef {}
    nat := ← IO.mkRef {}, ok := ← IO.mkRef {}, dc := ← IO.mkRef {}
    canon := ← IO.mkRef {}, args := ← IO.mkRef {}, deq := ← IO.mkRef {}
  }

abbrev E := ReaderT EState M

def cfg : E Config := return (← read).cfg

-- Looking for a definitional numeral value of x : Nat.

def nat? (x : Expr) : E (Option Nat) := do
  (← read).nat.memo x fun _ => do
    let mut x := x
    for i in [:256] do
      x ← whnf x
      if let .lit (.natVal n) := x then return some (i + n)
      else if x.isConstOf ``Nat.zero then return some i
      else if x.isAppOf ``Nat.succ then x := x.appArg!
      else break
    return none

def fin? (x : Expr) : E (Option Nat) :=
  nat? (.proj ``Fin 0 x)

def small (t : Expr) : MetaM Bool := return (← getLevel t).isEquiv .one

-- Recognize Sym2 before whnf reduces to Quot.

def domain (t : Expr) : E Dom := do
  (← read).dom.memo t fun _ => do
    let t ← whnfHeadPred t (fun e => return !(e.isAppOf ``Sym2))
    if t.isAppOf ``Fin then
      if let some n ← nat? t.appArg! then return .fin n
    if t.isConstOf ``Bool then return .bool
    if t.isAppOf ``Sym2 then
      if ← small t then return .sym t.appArg!
    return .other

/-- Congruence, with special handling of indices nested inside opaque
applications. Assumes inputs have defeq types; calls on argument pairs only
after all preceding arguments agree. -/
partial def argEq (x y : Expr) : E Bool := do
  if x == y then return true
  (← read).deq.memo (x, y) fun _ => withIncRecDepth do
    let t ← withImplicit <| whnf (← inferType x)
    if t.isAppOf ``Fin then
      if let some i ← fin? x then
        if let some j ← fin? y then return i == j
    if t.isConstOf ``Nat then
      if let some i ← nat? x then
        if let some j ← nat? y then return i == j
    if x.getAppFn == y.getAppFn && x.getAppNumArgs == y.getAppNumArgs then
      let mut ok := true
      for a in x.getAppArgs, b in y.getAppArgs do
        unless ← argEq a b do
          ok := false
          break
      if ok then return true
    if (← cfg).deep then isDefEq x y else withImplicit <| isDefEq x y

-- Trie down the application spine. At each successive argument try
-- matching with a defeq argument seen at that prefix.

partial def canon (e : Expr) : E Expr := do
  let s ← read
  if let .proj k i p := e then
    return mkProj k i (← withIncRecDepth <| canon p)
  let .app f x := e | return e
  s.canon.memo e fun _ => do
    let g ← withIncRecDepth <| canon f
    let ys := (← s.args.get)[g]?.getD []
    if let some y ← ys.findM? (argEq x) then return mkApp g y
    s.args.modify (·.insert g (x :: ys))
    return mkApp g x

/-! Verifying which overloaded operations we can dispatch on. -/

-- Cache on operation (including instance arguments) + extra arity;
-- test family determined by the head symbol.

def ok (f : Expr) (extra : Nat) (test : MetaM Bool) : E Bool := do
  (← read).ok.memo (f, extra) fun _ => test

def Op.arity : Op → Nat
  | .unary .. => 1
  | _ => 2

/-- Check the operator reduces definitionally to the standard real operation
(pointwise for extra application arguments). For example, `+` on `Mat d`
will be tested as `(x + y) i j ≟ x i j + y i j` once, not per application. -/
def Op.test (op : Op) (f : Expr) (n : Nat) : MetaM Bool := do
  forallBoundedTelescope (← inferType f) (op.arity + n) fun args t => do
    unless args.size == op.arity + n do return false
    unless ← isDefEq t realE do return false
    let ts := args.extract op.arity
    let e := mkAppN f args
    match op with
    | .unary sym _ =>
      unless ← real args[0]! ts do return false
      isDefEq e (mkApp sym (mkAppN args[0]! ts))
    | .binary sym _ scalar =>
      let us := if scalar then #[] else ts
      unless ← real args[0]! us <&&> real args[1]! ts do return false
      isDefEq e (mkApp2 sym (mkAppN args[0]! us) (mkAppN args[1]! ts))
    | .pow =>
      unless ← real args[0]! ts do return false
      unless ← isDefEq (← inferType args[1]!) q(Nat) do return false
      isDefEq e (mkApp2 powE (mkAppN args[0]! ts) args[1]!)
where
  real (x : Expr) (ts : Array Expr) : MetaM Bool := do
    let mut t ← inferType x
    for i in ts do
      let .forallE _ d b _ ← whnf t | return false
      unless ← isDefEq d (← inferType i) do return false
      t := b.instantiate1 i
    isDefEq t realE

def ops : HashMap Name (Nat × Op) :=
  let a := Op.binary addE .plus
  let s := Op.binary subE .sub
  let m := Op.binary mulE .times
  let d := Op.binary divE .div
  let sm := Op.binary mulE .times true
  HashMap.ofList [
    (``HAdd.hAdd, 6, a), (``HSub.hSub, 6, s), (``HMul.hMul, 6, m), (``HDiv.hDiv, 6, d),
    (``Add.add, 4, a), (``Sub.sub, 4, s), (``Mul.mul, 4, m), (``Div.div, 4, d),
    (``HSMul.hSMul, 6, sm), (``SMul.smul, 5, sm),
    (``Neg.neg, 3, .unary negE .neg), (``Inv.inv, 3, .unary invE .inv),
    (``HPow.hPow, 6, .pow), (``Pow.pow, 5, .pow)]

def opView (op : Op) (e : Expr) (n : Nat) : E V := do
  let f := e.getBoundedAppFn (op.arity + n)
  unless ← ok f n (op.test f n) do return .atom
  let ts := e.getBoundedAppArgs n
  match op with
  | .unary _ k => return k (mkAppN (e.getRevArg! n) ts)
  | .binary _ k scalar =>
    let x := e.getRevArg! (n + 1)
    return k (if scalar then x else mkAppN x ts) (mkAppN (e.getRevArg! n) ts)
  | .pow =>
    let some k ← nat? (e.getRevArg! n) | return .atom
    if k > 256 then return .atom
    return .pow (mkAppN (e.getRevArg! (n + 1)) ts) k

def literal (e : Expr) (n : Nat) (v : V) (rhs : Expr) : E V := do
  let f := e.getBoundedAppFn n
  let b ← ok f n <|
    forallBoundedTelescope (← inferType f) n fun xs t => do
      unless xs.size == n do return false
      unless ← isDefEq t realE do return false
      isDefEq (mkAppN f xs) rhs
  return if b then v else .atom

/-! Concrete sums -/

def allFinset (d : Dom) : Expr :=
  match d with
  | .bool => q((Finset.univ : Finset Bool))
  | .fin n =>
    let n : Q(ℕ) := lit n
    q((Finset.univ : Finset (Fin $n)))
  | _ => unreachable!

-- Use an equality lemma, applied to any extra arguments.

def rewrite (h : Expr) (xs : Array Expr := #[]) : E V := do
  let some (_, _, b) := (← inferType h).eq? | unreachable!
  let mut h := h
  for x in xs do
    h ← mkCongrFun h x
  return .rewrite (mkAppN b xs) h

def monE : Expr := q((inferInstance : AddCommMonoid ℝ))

def sumFin (n : Nat) (f : Expr) : E V := do
  let t i := mkApp f (idx n i)
  let pair := mkApp2 addE
  match n with
  | 4 => return .sum ``K.sum4 f (pair (pair (t 0) (t 1)) (pair (t 2) (t 3)))
  | 3 => return .sum ``K.sum3 f (pair (pair (t 0) (t 1)) (t 2))
  | 2 => return .sum ``K.sum2 f (pair (t 0) (t 1))
  | 0 => rewrite (mkApp (mkConst ``K.sum0) f)
  | n + 1 => rewrite (mkApp2 (mkConst ``K.sumSucc) (lit n) f)

def sumView (e : Expr) (args : Array Expr) : E V := do
  let ι := args[0]!
  let α := args[1]!
  let inst := args[2]!
  let s := args[3]!
  let f := args[4]!
  let d ← domain ι
  match d with
  | .sym .. | .other => return .atom
  | .bool => pure ()
  | .fin n => if n > (← cfg).limit then return .atom
  if args.size == 5 then
    -- Codomain ℝ by assumption.
    unless ← ok e.appFn! 0 (isDefEq inst monE <&&> isDefEq s (allFinset d)) do
      return .atom
    if let .fin n := d then return ← sumFin n f
    return ← rewrite (mkApp (mkConst ``K.sumBool) f)
  else
    -- Overapplication of non-dependent Pi
    let .forallE _ A B _ ← whnf α | return .atom
    if B.hasLooseBVars then return .atom
    unless ← small A <&&> small B do return .atom
    let some mon ← synthInstance? (mkApp (mkConst ``AddCommMonoid [.zero]) B)
      | return .atom
    let h := mkApp7 (mkConst ``K.sumApp) ι A B mon s f args[5]!
    let some (_, lhs, _) := (← inferType h).eq? | unreachable!
    unless ← isDefEq inst (lhs.getArg! 2) do return .atom
    rewrite h (args.extract 6)

def detView (e : Expr) : E V := do
  unless e.getAppNumArgs == 6 do return .atom
  let .fin n ← domain (e.getArg! 0) | return .atom
  if n > 6 then return .atom
  let op (k : Name) := mkApp2 (mkConst k [.zero]) realE (e.getArg! 4)
  let detLemma := match n with
    | 0 => op ``Matrix.det_fin_zero
    | 1 => op ``Matrix.det_fin_one
    | 2 => op ``Matrix.det_fin_two
    | 3 => op ``Matrix.det_fin_three
    | n + 1 => mkApp (op ``Matrix.det_succ_row_zero) (lit n)
  let h := mkApp detLemma e.appArg!
  let some (_, lhs, b) := (← inferType h).eq? | unreachable!
  unless ← isDefEq (e.getArg! 1) (lhs.getArg! 1) do return .atom
  unless ← isDefEq (e.getArg! 2) (lhs.getArg! 2) do return .atom
  return .rewrite b h

/-! Decisions and indexing -/

def noE : Expr := q((rfl : false = false))

def tryDc (p d : Expr) : E (Option (Bool × Expr)) := do
  let e ← whnf d
  if e.isAppOf ``Decidable.isTrue then
    return some (true, mkApp3 (mkConst ``K.pos) p d yesE)
  if e.isAppOf ``Decidable.isFalse then
    return some (false, mkApp3 (mkConst ``K.neg) p d noE)
  return none

def decide? (p : Expr) (hint : Option Expr := none) : E (Option (Bool × Expr)) := do
  let dc := (← read).dc
  if let some d := hint then
    if let some (some r) := (← dc.get)[p]? then return some r
    if let some r ← tryDc p d then
      dc.modify (·.insert p (some r))
      return some r
  dc.memo p fun _ => do
    if let some (t, x, y) := p.eq? then
      if let .fin n ← domain t then
        let d := mkApp3 (mkConst ``instDecidableEqFin) (lit n) x y
        if let some r ← tryDc p d then return some r
    let some d ← synthInstance? (mkApp (mkConst ``Decidable) p) | return none
    tryDc p d

def iteView (e : Expr) (args : Array Expr) : E V := do
  let some (b, h) ← decide? args[1]! args[2]! | return .atom
  let dep := e.isAppOf ``dite
  let k :=
    if dep then if b then ``dif_pos else ``dif_neg
    else if b then ``if_pos else ``if_neg
  let pf := mkApp6 (mkConst k e.getAppFn.constLevels!)
    args[1]! args[2]! h args[0]! args[3]! args[4]!
  if args.size > 5 then return ← rewrite pf (args.extract 5)
  let x := if b then args[3]! else args[4]!
  return .rewrite (if dep then mkApp x h else x) pf

def singleView (e : Expr) (args : Array Expr) : E V := do
  let t := args[0]!
  let x := args[4]!
  let B := (mkApp args[1]! x).headBeta
  let z := (mkApp args[2]! x).headBeta
  unless (← isDefEq args[1]! (mkLambda `_ .default t B)) do return .atom
  unless (← isDefEq args[2]! (mkLambda `_ .default t z)) do return .atom
  let h := mkApp7 (mkConst ``Pi.single_apply e.getAppFn.constLevels!)
    t args[3]! B z x args[5]! args[6]!
  rewrite h (args.extract 7)

def tupleView (k : Name) (fn : Expr) (args : Array Expr) : E V := do
  let last := k == ``Fin.lastCases || k == ``Fin.snoc
  let swap := k == ``Fin.snoc
  let some n ← nat? args[0]! | return .atom
  let some i ← fin? args[4]! | return .atom
  if i > n then return .atom
  if last then
    let th :=
      if swap then if i == n then ``Fin.snoc_last else ``Fin.snoc_castSucc
      else if i == n then ``Fin.lastCases_last else ``Fin.lastCases_castSucc
    let f := mkApp4 (mkConst th fn.constLevels!) args[0]! args[1]!
      args[if swap then 3 else 2]! args[if swap then 2 else 3]!
    return ← rewrite (if i == n then f else mkApp f (idx n i)) (args.extract 5)
  let x := if i == 0 then args[2]! else mkApp args[3]! (idx n (i - 1))
  return .delta (mkAppN x (args.extract 5))

def symAtom (e : Expr) : E V := do
  let .app f p := e | return .atom
  let p := p.headBeta.consumeMData
  unless p.isAppOfArity ``Sym2.mk 3 do return .atom
  let t := p.getArg! 0
  let .fin _ ← domain t | return .atom
  let x := p.getArg! 1
  let y := p.getArg! 2
  let some i ← fin? x | return .atom
  let some j ← fin? y | return .atom
  unless i > j do return .atom
  let .forallE _ _ b _ ← whnf (← inferType f) | return .atom
  if b.hasLooseBVars then return .atom
  rewrite (mkApp4 (mkConst ``K.swapSym) t f x y)

def core (e : Expr) : E V := do
  -- Recursors, matchers on concrete values, quotient reduction.
  let r ← withConfig (fun c => {c with proj := .yesWithDelta}) <| whnfCore e
  return if r == e then .atom else .delta r

-- Dispatch on constant head k. As in view generally, e has real type;
-- in particular an operation like Finset.sum won't be underapplied.

def viewConst (k : Name) (e : Expr) : E V := do
  let cfg ← cfg
  if cfg.stop.contains k then return .atom
  if let some (a, op) := ops[k]? then return ← opView op e (e.getAppNumArgs - a)
  if cfg.delta.contains k ||
      ((k == ``DFunLike.coe || k == ``EquivLike.coe) && shouldCoe (e.getArg! 4)) ||
      (k == ``Equiv.toFun && shouldCoe (e.getArg! 2)) then
    if let some v ← unfoldDefinition? e then return .delta v
  if k == ``Finset.sum then return ← sumView e e.getAppArgs
  if k == ``OfNat.ofNat then
    let some i ← nat? (e.getArg! 1) | return .atom
    let n := e.getAppNumArgs - 3
    if i == 0 then return ← literal e n .zero zeroE
    if i == 1 then return ← literal e n .one oneE
    return ← literal e n (.cast i) (mkApp castE (lit i))
  if k == ``ite || k == ``dite then return ← iteView e e.getAppArgs
  if k == ``Fin.cons || k == ``Fin.cases || k == ``Fin.snoc || k == ``Fin.lastCases then
    return ← tupleView k e.getAppFn e.getAppArgs
  if k == ``Zero.zero then return ← literal e (e.getAppNumArgs - 2) .zero zeroE
  if k == ``One.one then return ← literal e (e.getAppNumArgs - 2) .one oneE
  if k == ``Nat.cast || k == ``NatCast.natCast then
    let some i ← nat? (e.getArg! 2) | return .atom
    return ← literal e (e.getAppNumArgs - 3) (.cast i) (mkApp castE (lit i))
  if k == ``Matrix.det then return ← detView e
  if k == ``Pi.single then return ← singleView e e.getAppArgs
  core e
where
  shouldCoe (f : Expr) : Bool :=
    f.isAppOf ``Matrix.of || f.isAppOf ``Sym2.lift

def viewRaw (e : Expr) : E V := do
  match e.getAppFn with
  | .const k _ => viewConst k e
  | .fvar id =>
    let cfg ← cfg
    if (cfg.zeta || cfg.delta.contains id.name) && !cfg.stop.contains id.name then
      if let some v := (← id.getDecl).value? then return .delta (e.updateFn (← instantiateMVars v))
    return .atom
  | .lam .. => return .delta e.headBeta
  | .letE _ _ v b _ => return .delta (e.updateFn (b.instantiate1 v))
  | .mdata _ f => return .delta (e.updateFn f)
  | _ => core e

/-- Given an expression of real type, present it to the evaluator.
Besides the ordinary real arithmetic operations, handles overapplied
operations on tensor types; e.g. `(A+B) i j` becomes a `.plus`. -/
def view (e : Expr) : E V := do
  let v ← viewRaw e
  if let .atom := v then symAtom e else return v

/-! Evaluation. Build `x = p` cert. -/

partial def power (x : Expr) (a : Cert) (n : Nat) : M Cert := do
  if n == 0 then return ⟨u, mkApp (mkConst ``K.Eval.powZero) x⟩
  if n == 1 then return ⟨a.p, mkApp3 (mkConst ``K.Eval.powOne) x a.e a.pf⟩
  if n % 2 == 0 then
    let b ← power x a (n / 2)
    let c ← mul b.p b.p
    return ⟨c.p, mkApp6 (mkConst ``K.Eval.powEven) x b.e c.e (lit (n / 2)) b.pf c.pf⟩
  let b ← power x a (n - 1)
  let c ← mul a.p b.p
  return ⟨c.p, mkApp8 (mkConst ``K.Eval.powSucc) x a.e b.e c.e (lit (n - 1)) a.pf b.pf c.pf⟩

def Cert.rewrite (x y pf : Expr) (a : Cert) : Cert :=
  ⟨a.p, mkApp6 (mkConst ``Eq.trans [.one]) realE x y a.e pf a.pf⟩

partial def eval (e : Expr) : E Cert := do
  let cache := (← read).eval
  if let some b := (← cache.get)[e]? then
    if let some a := b then return a
    throwError "cyclic evaluation (check rewrite rules) at {e}"
  checkSystem "entries"
  cache.modify (·.insert e none)
  let a ← withIncRecDepth step
  cache.modify (·.insert e (some a))
  return a
where
  step : E Cert := do
    match ← view e with
    | .delta x => eval x
    | .rewrite x pf => return (← eval x).rewrite e x pf
    | .atom =>
      let k ← canon e
      if let some r := (← (← read).rules.get)[k]? then
        return (← eval r.right).rewrite r.left r.right r.pf
      let v ← fresh k
      return ⟨← atom v, mkApp (mkConst ``K.Eval.atom) k⟩
    | .plus x y =>
      let a ← eval x
      let b ← eval y
      if b.p.isZero then
        return ⟨a.p, mkApp5 (mkConst ``K.Eval.plusL) x y a.e a.pf b.pf⟩
      if a.p.isZero then
        return ⟨b.p, mkApp5 (mkConst ``K.Eval.plusR) x y b.e a.pf b.pf⟩
      let c ← add a.p b.p
      return ⟨c.p, mkApp8 (mkConst ``K.Eval.plus) x y a.e b.e c.e a.pf b.pf c.pf⟩
    | .times x y =>
      let a ← eval x
      if a.p.isZero then return ⟨z, mkApp3 (mkConst ``K.Eval.zeroL) x a.pf y⟩
      let b ← eval y
      if b.p.isZero then return ⟨z, mkApp3 (mkConst ``K.Eval.zeroR) y b.pf x⟩
      let c ← mul a.p b.p
      return ⟨c.p, mkApp8 (mkConst ``K.Eval.times) x y a.e b.e c.e a.pf b.pf c.pf⟩
    | .sub x y =>
      let a ← eval x
      let b ← eval y
      let c ← sub a.p b.p
      return ⟨c.p, mkApp8 (mkConst ``K.Eval.minus) x y a.e b.e c.e a.pf b.pf c.pf⟩
    | .neg x =>
      let a ← eval x
      let b ← sub z a.p
      return ⟨b.p, mkApp5 (mkConst ``K.Eval.neg) x a.e b.e a.pf b.pf⟩
    | .inv x =>
      let a ← eval x
      let b ← inverse a.p
      return ⟨b.p, mkApp5 (mkConst ``K.Eval.inv) x a.e b.e a.pf b.pf⟩
    | .div x y =>
      let a ← eval (mkApp2 mulE x (mkApp invE y))
      return ⟨a.p, mkApp4 (mkConst ``K.Eval.div) x y a.e a.pf⟩
    | .pow x n => power x (← eval x) n
    | .zero => return ⟨z, mkConst ``K.Eval.zero⟩
    | .one => return ⟨u, mkConst ``K.Eval.one⟩
    | .cast n => return ⟨← number n, mkApp (mkConst ``K.Eval.castNat) (lit n)⟩
    | .sum lem f body =>
      let a ← eval body
      return ⟨a.p, mkApp3 (mkConst lem) f a.e a.pf⟩

/-- Record a lazy rewrite rule, reducing its left side to a single atom.
If multiple rules match an atom, only the first is used. -/
partial def rule (r : Rule) : E Unit := go r r.left
where
  go (r : Rule) (e : Expr) : E Unit := withIncRecDepth do
    match ← view e with
    | .delta x => go r x
    | .rewrite x pf =>
      let h := mkApp4 (mkConst ``Eq.symm [.one]) realE e x pf
      let k := mkApp6 (mkConst ``Eq.trans [.one]) realE x e r.right h r.pf
      go ⟨x, r.right, k⟩ x
    | .atom =>
      let a ← canon e
      let rules := (← read).rules
      unless (← rules.get).contains a do rules.modify (·.insert a r)
    | _ => throwError "rewrite rule left side must be atomic: {e}"

def fact (x y eq : Expr) : E Unit := do
  let a ← eval x
  let b ← eval y
  let c ← sub a.p b.p
  pushEq ⟨c.p, mkApp9 (mkConst ``K.Eval.fromEq) x y a.e b.e c.e eq a.pf b.pf c.pf⟩

def modIdeal (x : Expr) (a : Cert) : M Cert := do
  let b ← reduce a.p
  if a.p == b.p then return a
  return b.rewrite x a.e a.pf

def finish (x y : Expr) : E Expr := do
  let mut a ← eval x
  let mut b ← eval y
  if a.p != b.p then
    a ← modIdeal x a
    b ← modIdeal y b
    if a.p != b.p then
      let c ← sub a.p b.p
      throwError "entries failed at {x} = {y}\nReduced difference begins: {first c.p}"
  return mkApp5 (mkConst ``K.Eval.eq) x y a.e a.pf b.pf

end

/-! ## Frontend -/

public meta section

open Lean Meta
open Price (realE)

private def idxAll (n : Nat) (P : Expr) (ps : Array Expr) : Expr := Id.run do
  if n == 4 then return mkAppN (mkApp (mkConst ``K.all4) P) ps
  if n == 3 then return mkAppN (mkApp (mkConst ``K.all3) P) ps
  if n == 2 then return mkAppN (mkApp (mkConst ``K.all2) P) ps
  let mut h := mkApp2 (mkConst ``K.below0) (lit n) P
  for p in ps, i in [:n] do
    h := mkApp6 (mkConst ``K.belowSucc) (lit n) P (lit i) Price.yesE h p
  return mkApp3 (mkConst ``K.allFin) (lit n) P h

private def nz (x y pf : Expr) : E Unit := do
  let h := mkApp3 (mkConst ``K.nzDiff) x y pf
  let some (_, l, r) := (← inferType h).eq? | unreachable!
  fact l r h

/-- Traverse a goal or assumption (if `h` supplied). Return the proof
(the original one for assumptions); for assumptions, also record the
rules or add to the ideal as appropriate. -/
private partial def walk (rw : Bool) (t : Expr) (h : Option Expr := none) :
    E Expr := withIncRecDepth do
  checkSystem "entries"
  let t ← whnfHeadPred t (fun e => return !(e.isAppOf ``Ne))
  if let some (α, x, y) := t.eq? then return ← equation α x y
  if let some (A, B) := t.and? then
    let p ← walk rw A (h.map (mkApp3 (mkConst ``And.left) A B))
    let q ← walk rw B (h.map (mkApp3 (mkConst ``And.right) A B))
    return h.getD (mkApp4 (mkConst ``And.intro) A B p q)
  if let .forallE _ A b _ := t then return ← all A b
  if t.isAppOf ``Ne && !rw then
    if let some pf := h then
      if ← isDefEq (t.getArg! 0) realE then
        nz (t.getArg! 1) (t.getArg! 2) pf
        return pf
  throwError "entries: expected equality, conjunction, finite ∀ or scalar ≠ fact; got {t}"
where
  equation (α x y : Expr) : E Expr := do
    match ← whnf α with
    | .const ``Real _ =>
      match h with
      | none => finish x y
      | some pf =>
        if rw then rule ⟨x, y, pf⟩ else fact x y pf
        return pf
    | .forallE n A b _ =>
      let B := mkLambda n .default A b
      unless ← small A <&&> withLocalDeclD n A (fun i => small (b.instantiate1 i)) do
        throwError "entries: expected Type 0 in {α}"
      let atFn := mkApp4 (mkConst ``K.appEq) A B x y
      let goal := (← inferType atFn).bindingBody!
      let p ← walk rw goal (h.map (mkApp atFn))
      return h.getD (mkApp5 (mkConst ``K.funextEq) A B x y p)
    | _ => throwError "entries: unsupported component type {α}"
  all (A b : Expr) : E Expr := do
    let P := mkLambda `i .default A b
    let step := fun i => walk rw (b.instantiate1 i) (h.map (mkApp · i))
    match ← domain A with
    | .fin n =>
      if n > (← cfg).limit then throwError "entries: index type too large: {A}"
      let mut ps := #[]
      for i in [:n] do ps := ps.push (← step (idx n i))
      return h.getD (idxAll n P ps)
    | .bool =>
      let p ← step (mkConst ``Bool.false)
      let q ← step (mkConst ``Bool.true)
      return h.getD (mkApp3 (mkConst ``K.allBool) P p q)
    | .sym T =>
      let use := mkApp2 (mkConst ``K.symUse) T P
      let p ← walk rw (← inferType use).bindingBody! (h.map (mkApp use))
      return h.getD (mkApp3 (mkConst ``K.allSym) T P p)
    | .other =>
      if ← isProp A then
        if let some (pos, p) ← decide? A then
          if pos then
            let q ← step p
            return h.getD (mkApp4 (mkConst ``K.impPos) A P p q)
          else
            return h.getD (mkApp3 (mkConst ``K.impNeg) A P p)
      throwError "entries: unsupported binder or undecidable condition {A}"

/-- Arguments to `prove`; correspond to the tactic options. `rules` is the `rw` option, `priority` is `first`,
`rounds` is `gb`. -/
structure Args where
  cfg : Config := {}
  rules : Array Expr := #[]
  priority : Array Expr := #[]
  facts : Array Expr := #[]
  rounds : Nat := 0
  check : Bool := false

private def ready (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "entries: unresolved metavariable in {e}"
  return e

private def feed (rw : Bool) (e : Expr) : E Unit := do
  let h ← ready e
  let t ← ready (← inferType h)
  unless ← isProp t do throwError "entries: expected proof, got {h}"
  discard <| walk rw t h

private def search (a : Args) (t : Expr) : E Expr := do
  for e in a.rules do feed true e
  for x in a.priority do feed false (← mkEqRefl (← ready x))
  for e in a.facts do feed false e
  complete a.rounds
  if let some h := (← (← readThe State).system.get).impossible? then
    return mkApp2 (mkConst ``False.elim [.zero]) t h
  withTheReader State (fun s => { s with inGoal := true }) <| walk false t

/-- Try to prove `t` by `entries`. Inputs should be fully elaborated. -/
def prove (a : Args) (t : Expr) : MetaM Expr := do
  let ctx ← getMCtx
  withNewMCtxDepth do
    let t ← ready t
    unless ← isProp t do throwError "entries: expected proposition"
    let m := search a t
    let h ← withConfig (fun _ => {}) <| (m.run (← EState.new a.cfg)).run (← State.new)
    let h := ShareCommon.shareCommon (← ready h)
    if a.check then
      withTransparency .all do
        check h
        unless ← isDefEq (← inferType h) t do throwError "entries: internal type mismatch"
    if !(← getPostponed).isEmpty ||
        (h.findLevelMVar? fun id => (ctx.findLevelDecl? id).isNone).isSome then
      throwError "entries: unresolved universe constraints"
    return h

open Elab Tactic

namespace EntryArg
public syntax defs := &"defs" " := " "[" ident,* "]"
public syntax stop := &"stop" " := " "[" ident,* "]"
public syntax rw := &"rw" " := " "[" term,* "]"
public syntax first := &"first" " := " "[" term,* "]"
public syntax gb := &"gb" " := " num
public syntax limit := &"limit" " := " num
public syntax zeta := &"zeta"
public syntax deep := &"deep"
public syntax check := &"check"
public syntax setting :=
  "(" (EntryArg.defs <|> EntryArg.stop <|> EntryArg.rw <|> EntryArg.first <|>
    EntryArg.gb <|> EntryArg.limit) ")"
public syntax flag := "+" (EntryArg.zeta <|> EntryArg.deep <|> EntryArg.check)
end EntryArg

/-- One configuration argument to the `entries` tactic. -/
public syntax entryArg := EntryArg.setting <|> EntryArg.flag

private def addHeads (s : NameSet) (ids : Array Ident) : TacticM NameSet := do
  let mut s := s
  for i in ids do
    if let some (.fvar id, []) ← resolveLocalName i.getId then
      s := s.insert id.name
    else
      s := s.insert (← resolveGlobalConstNoOverload i)
  return s

private def terms (ts : Array Term) : TacticM (Array Expr) :=
  ts.mapM (elabTerm · none)

private def arg (a : Args) (stx : Syntax) : TacticM Args :=
  match stx with
  | `(entryArg| (defs := [$is,*])) => do
    return { a with cfg.delta := ← addHeads a.cfg.delta is.getElems }
  | `(entryArg| (stop := [$is,*])) => do
    return { a with cfg.stop := ← addHeads a.cfg.stop is.getElems }
  | `(entryArg| (rw := [$ts,*])) => do
    return { a with rules := a.rules ++ (← terms ts.getElems) }
  | `(entryArg| (first := [$ts,*])) => do
    return { a with priority := a.priority ++ (← terms ts.getElems) }
  | `(entryArg| (gb := $n)) => return { a with rounds := n.getNat }
  | `(entryArg| (limit := $n)) => return { a with cfg.limit := n.getNat }
  | `(entryArg| +zeta) => return { a with cfg.zeta := true }
  | `(entryArg| +deep) => return { a with cfg.deep := true }
  | `(entryArg| +check) => return { a with check := true }
  | _ => throwUnsupportedSyntax

/-- Prove concrete coordinate polynomial identities over ℝ by enumeration.
Example syntax: `entries (defs := [foo]) (rw := [h]) [h₁, h₂]`.
`defs` extends the expansion whitelist for lazy component evaluation;
`rw` supplies equations defining otherwise atomic components;
the optional final list gives equations used for polynomial reduction
(optional `(gb := 2)` for two Gröbner rounds). -/
scoped syntax &"entries" (ppSpace colGt entryArg)* (colGt " [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| entries $args:entryArg* $[[$hyps,*]]?) => withMainContext do
    let g ← getMainGoal
    let mut a : Args := {}
    for stx in args do a ← arg a stx
    if let some hs := hyps then
      a := { a with facts := ← terms hs.getElems }
    if (← getMainGoal) != g then throwError "entries: main goal changed"
    let h ← prove a (← g.getType)
    g.checkNotAssigned `entries
    g.assign h
    replaceMainGoal []

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
