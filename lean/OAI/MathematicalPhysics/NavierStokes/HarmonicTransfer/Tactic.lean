module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConeCertificate.CostCone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketCoefficientBounds

/-!
# `cost_le` — comparisons of packet costs

Uses the reflection checker in `ConeCertificate.CostCone`. For expressions with at
most a few variables, such as the size of z. See intended use below.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ConeCertificate

open Analysis.AsymptoticField

/-! Lifting scalar expressions to costs. We keep the `Cost` expression
as such for final definitional equality, so we don't have to compare
cost expressions expanded all the way to scalar operations. -/

def Term.copy (x : Term) (f : Scale → Env → ℝ) (h : ∀ s e, f s e = x.val s e) : Term where
  val := f
  eval := x.eval
  ok s _ _ _ _ m b := by rw [h]; exact x.ok s m b

structure CT where
  val : Scale → Env → Cost
  (l d k : Term)
  eq : ∀ s e, val s e = ⟨l.val s e, d.val s e, k.val s e⟩

namespace CT

def l' (x : CT) := x.l.copy (fun s e => (x.val s e).lo) fun s e =>
  congrArg Cost.lo (x.eq s e)
def d' (x : CT) := x.d.copy (fun s e => (x.val s e).d) fun s e =>
  congrArg Cost.d (x.eq s e)
def k' (x : CT) := x.k.copy (fun s e => (x.val s e).k) fun s e =>
  congrArg Cost.k (x.eq s e)

def basic (l d k : Term) : CT :=
  ⟨fun s e => ⟨l.val s e, d.val s e, k.val s e⟩, l, d, k, fun _ _ => rfl⟩

def top (x : CT) := (x.l.max x.d).max x.k

def diag (x y : CT) := (x.d.mul y.d).max (x.k.mul y.k)

def mul (x y : CT) : CT where
  val s e := x.val s e * y.val s e
  l := (x.l.mul y.l).max (x.diag y)
  d := ((x.l.mul y.d).max (x.d.mul y.l)).max (x.diag y)
  k := (x.k.mul y.top).max (x.top.mul y.k)
  eq _ _ := by rw [x.eq, y.eq]; rfl

def max (x y : CT) : CT where
  val s e := x.val s e ⊔ y.val s e
  l := x.l.max y.l
  d := x.d.max y.d
  k := x.k.max y.k
  eq _ _ := by rw [x.eq, y.eq]; rfl

def min (x y : CT) : CT where
  val s e := x.val s e ⊓ y.val s e
  l := x.l.min y.l
  d := x.d.min y.d
  k := x.k.min y.k
  eq _ _ := by rw [x.eq, y.eq]; rfl

def had (x y : CT) : CT where
  val s e := (x.val s e).had (y.val s e)
  l := x.l.mul y.l
  d := x.d.mul y.d
  k := x.k.mul y.k
  eq _ _ := by rw [x.eq, y.eq]; rfl

def smul (x : Term) (y : CT) : CT where
  val s e := x.val s e • y.val s e
  l := x.mul y.l
  d := x.mul y.d
  k := x.mul y.k
  eq _ _ := by rw [y.eq]; rfl

def one : CT where
  val _ _ := 1
  l := .const .one
  d := .const .zero
  k := .const .zero
  eq _ _ := rfl

def power (x : CT) (n : ℕ) : CT :=
  Nat.rec one (fun _ p => p.mul x) n

theorem power_val (x : CT) (s e) (n : ℕ) : (x.power n).val s e = x.val s e ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Cost.pow_succ, ← ih]; rfl

def pow (x : CT) (n : ℕ) : CT where
  val s e := x.val s e ^ n
  l := (x.power n).l
  d := (x.power n).d
  k := (x.power n).k
  eq s e := (power_val x s e n).symm.trans ((x.power n).eq s e)

end CT

def checks (fs : List Fact) (k d : ℕ) (c : Cert k) (x y : Term) : Bool :=
  c.check ((Fact.mk false x y).flip :: fs) d .start

theorem costProves (x y : CT) (fs : List Fact)
    (k d : ℕ) (l b t : Cert k)
    (hc : (checks fs k d l x.l y.l && checks fs k d b x.d y.d && checks fs k d t x.k y.k)
      = true)
    (s : Scale) (env : Env) (hf : Holds s env fs) (hk : env.length = k) :
    x.val s env ≤ y.val s env := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  rw [x.eq, y.eq]
  exact ⟨proves ⟨false, x.l, y.l⟩ fs k d l hc.1.1 s env hf hk,
    proves ⟨false, x.d, y.d⟩ fs k d b hc.1.2 s env hf hk,
    proves ⟨false, x.k, y.k⟩ fs k d t hc.2 s env hf hk⟩

end HarmonicTransfer.ConeCertificate
end

public meta section
namespace HarmonicTransfer.ConeSearch

open Analysis.AsymptoticField Lean Meta ConeCertificate

/-! ## Reification -/

structure Atom where
  expr : Expr
  key : Expr
  nn? : Option Expr

structure State where
  scale : Expr
  stops : Array Expr
  atoms : Array Atom := #[]
  cache : Std.HashMap Expr Expr := {}

abbrev M := StateRefT State MetaM

def atom (expr key : Expr) (nn? : Option Expr := none) : M Expr := do
  let atoms := (← get).atoms
  let i ← match ← atoms.findIdxM? fun a =>
      withReducibleAndInstances (isDefEq a.key key) with
    | some i => pure i
    | none =>
      modify fun s => { s with atoms := atoms.push {expr, key, nn?} }
      pure atoms.size
  return mkApp (mkConst ``Term.var) (mkRawNatLit i)

def memo (α : Name) (x : Expr) (f : Unit → M Expr) : M Expr := withIncRecDepth do
  unless ← isDefEq (← inferType x) (mkConst α) do
    throwError "cost_le: unexpected operand type"
  if let some y := (← get).cache[x]? then return y
  let y ← f ()
  modify fun s => {s with cache := s.cache.insert x y}
  return y

def heads : NameSet := .ofList [
  ``HMul.hMul, ``HDiv.hDiv, ``Inv.inv, ``HPow.hPow, ``Max.max, ``Min.min,
  ``Cost.lo, ``Cost.d, ``Cost.k, ``Cost.mk, ``Cost.had, ``HSMul.hSMul,
  ``Norm.norm, ``Real.exp, ``Real.sqrt,
  ``Neg.neg, ``HAdd.hAdd, ``HSub.hSub]

def stop (stops : Array Expr) (e : Expr) : MetaM Bool :=
  stops.anyM fun x => withReducibleAndInstances (isDefEq x e)

def head (x : Expr) (scalar : Bool) (stops : Array Expr := #[]) : MetaM Expr :=
  whnfHeadPred x fun e => do
    if ← stop stops e then return false
    let some n := e.getAppFn.constName? | return true
    if scalar && n == ``OfNat.ofNat then return false
    return !heads.contains n

partial def whnfNat? (e : Expr) : MetaM (Option Nat) := withIncRecDepth do
  let e ← whnf e
  if let some k := getRawNatValue? e then return some k
  match_expr e with
  | Nat.zero => return some 0
  | Nat.succ n => return (← whnfNat? n).map Nat.succ
  | _ => return none

def nat? (e : Expr) : MetaM (Option Nat) := do
  let e ← if e.hasFVar then zetaReduce e else pure e
  if e.hasFVar || e.hasMVar then return none
  whnfNat? e

/-- Try a constant leaf. Check code (tfast assumes types/instances). -/
def constant? (s x : Expr) : MetaM (Option Expr) := do
  try
    let q := mkApp2 (mkConst ``Coeff.ofTerm) (← TFast.reify x) (← mkEqRefl (toExpr true))
    Meta.check q
    unless ← isDefEq (mkApp2 (mkConst ``Coeff.val) q s) x do return none
    return some q
  catch _ => return none

def unknown (x e : Expr) : M Expr := do
  match_expr e with
  | Norm.norm _ _ y =>
    let nn? ← try some <$> mkAppM ``norm_nonneg #[y] catch _ => pure none
    atom x e nn?
  | _ => atom x e

def leaf (x e : Expr) : M Expr := do
  if let some q ← constant? (← get).scale e then
    return mkApp (mkConst ``Term.const) q
  unknown x e

mutual

partial def scalar (x : Expr) : M Expr := memo ``Real x fun _ => do
  let stops := (← get).stops
  let e ← head x true stops
  if ← stop stops e then return ← unknown x e
  match_expr e with
  | HMul.hMul _ _ _ _ x y =>
    return mkApp2 (mkConst ``Term.mul) (← scalar x) (← scalar y)
  | HDiv.hDiv _ _ _ _ x y =>
    return mkApp2 (mkConst ``Term.div) (← scalar x) (← scalar y)
  | Max.max _ _ x y =>
    return mkApp2 (mkConst ``Term.max) (← scalar x) (← scalar y)
  | Min.min _ _ x y =>
    return mkApp2 (mkConst ``Term.min) (← scalar x) (← scalar y)
  | Inv.inv _ _ x => return mkApp (mkConst ``Term.inv) (← scalar x)
  | HPow.hPow _ α _ _ y n =>
    if ← isDefEq α (mkConst ``Nat) then
      if let some k ← nat? n then
        return mkApp2 (mkConst ``Term.pow) (← scalar y) (mkRawNatLit k)
    leaf x e
  | Cost.lo c => return mkApp (mkConst ``CT.l') (← cost c)
  | Cost.d c => return mkApp (mkConst ``CT.d') (← cost c)
  | Cost.k c => return mkApp (mkConst ``CT.k') (← cost c)
  | _ => leaf x e

partial def cost (x : Expr) : M Expr := memo ``Cost x fun _ => do
  let e ← head x false
  match_expr e with
  | HMul.hMul _ _ _ _ x y => return mkApp2 (mkConst ``CT.mul) (← cost x) (← cost y)
  | Max.max _ _ x y => return mkApp2 (mkConst ``CT.max) (← cost x) (← cost y)
  | Min.min _ _ x y => return mkApp2 (mkConst ``CT.min) (← cost x) (← cost y)
  | Cost.had x y => return mkApp2 (mkConst ``CT.had) (← cost x) (← cost y)
  | HSMul.hSMul _ _ _ _ a c =>
    return mkApp2 (mkConst ``CT.smul) (← scalar a) (← cost c)
  | Cost.mk l d k =>
    return mkApp3 (mkConst ``CT.basic) (← scalar l) (← scalar d) (← scalar k)
  | HPow.hPow _ α _ _ c n =>
    unless ← isDefEq α (mkConst ``Nat) do throwError "cost_le: expected natural power"
    let some k ← nat? n | throwError "cost_le: expected explicit natural power"
    if k > 20 then throwError "cost_le: Cost power too big ({k})"
    return mkApp2 (mkConst ``CT.pow) (← cost c) (mkRawNatLit k)
  | _ => throwError "cost_le: unsupported Cost expression{indentExpr x}"

end

structure Cmp (α : Type) where
  strict : Bool
  lhs : α
  rhs : α
  deriving Inhabited

def parse? (e : Expr) : Option (Expr × Cmp Expr) := do
  if let some (α, x, y) := e.le? then return (α, ⟨false, x, y⟩)
  if let some (α, x, y) := e.lt? then return (α, ⟨true, x, y⟩)
  none

def parse (e : Expr) : MetaM (Expr × Cmp Expr) := do
  let cmp ← whnfHeadPred e fun x => return (parse? x).isNone
  let some c := parse? cmp | throwError "cost_le: expected inequality{indentExpr e}"
  return c

def Cmp.fact (c : Cmp Expr) : Expr :=
  mkApp3 (mkConst ``ConeCertificate.Fact.mk) (toExpr c.strict) c.lhs c.rhs

structure Assm where
  orig : Cmp Expr
  code : Cmp Expr
  proof : Expr

def assumptions (facts : Array Expr) : M (Array Assm) :=
  facts.mapM fun proof => do
    let e ← instantiateMVars (← inferType proof)
    if e.hasMVar then throwError "cost_le: unresolved metavariables"
    let (α, orig) ← parse e
    unless ← isDefEq α (mkConst ``Real) do throwError "cost_le: expected ℝ fact"
    return {orig, code := ⟨orig.strict, ← scalar orig.lhs, ← scalar orig.rhs⟩, proof}

def applyProof (fn pf : Expr) : MetaM Expr := do
  Meta.checkApp fn pf
  return mkApp fn pf

def nnProof (s : Expr) (fs : Array Assm) (a : Atom) (i : Nat) : MetaM Expr := do
  if let some h := a.nn? then return h
  let rhs := mkApp (mkConst ``Term.var) (mkRawNatLit i)
  for f in fs do
    if f.code.rhs == rhs then
      if let some q ← constant? s f.orig.lhs then
        return ← applyProof (mkApp4 (mkConst ``nn_of_rel) s a.expr q (toExpr f.orig.strict)) f.proof
  throwError "cost_le: need explicit nonnegativity for{indentExpr a.expr}"

inductive Goal
  | real (cmp : Cmp Expr)
  | costs (x y : Expr)

def Goal.cmps : Goal → Array (Cmp Expr)
  | .real c => #[c]
  | .costs x y => #[``CT.l, ``CT.d, ``CT.k].map fun f =>
    ⟨false, mkApp (mkConst f) x, mkApp (mkConst f) y⟩

def reifyGoal (e : Expr) : M Goal := do
  let (α, goal) ← parse e
  if ← isDefEq α (mkConst ``Real) then
    return .real ⟨goal.strict, ← scalar goal.lhs, ← scalar goal.rhs⟩
  if !goal.strict && (← isDefEq α (mkConst ``Cost)) then
    return .costs (← cost goal.lhs) (← cost goal.rhs)
  throwError "cost_le: expected ≤ for Cost or ℝ inequality"

/-! ## Search

Make a DAG for evaluating the bounds. We keep orientation in the DAG;
nodes already have oriented arguments. Rational constants are exact, as
we'll scale with a common denominator.

Indexing invariants:
* DAG: topological; all op references already pushed. Only `atom`
  produces variable nodes in the reified expressions (hence variable
  indices are below the final atom count). For `Goal.costs` we
  build one DAG in three stages; to prove each of the three comparisons,
  evaluation uses the prefix up to the corresponding stage.
* During search, the centers vector and the completed box each have
  an entry per atom. All vectors within a box have `base.size`
  components, indexed by the rays (also in splits).
* As with correctness of the search itself, these aren't required
  for soundness: the proof is checked independently.
-/

inductive Op where
  | zero
  | coeff (num : Int) (den : Nat)
  | var (upper : Bool) (idx : Nat)
  | mul (x y : Nat)
  | pow (x n : Nat)
  | lattice (isMax upper : Bool) (x y : Nat)
  deriving Inhabited

structure Dag where
  ops : Array Op := #[]
  cache : Std.HashMap (Bool × Expr) Nat := {}
  den : Nat := 1

abbrev D := StateRefT Dag MetaM

def push (op : Op) : D Nat := do
  let i := (← get).ops.size
  modify fun s => {s with ops := s.ops.push op}
  return i

def nat (e : Expr) : D Nat := do
  let some k ← whnfNat? e | throwError "cost_le: couldn't reduce numeral{indentExpr e}"
  return k

def coeff (upper : Bool) (q : Expr) : D Nat := do
  let e ← whnf (mkApp (mkConst ``Coeff.coeff) q)
  match_expr e with
  | Option.none _ => push .zero
  | Option.some _ q =>
    let p ← nat (mkApp (mkConst ``Separate.Q.pos) q)
    let n ← nat (mkApp (mkConst ``Separate.Q.neg) q)
    let d ← nat (mkApp (mkConst ``Separate.Q.den) q)
    modify fun s => {s with den := s.den.lcm d}
    let r : Int := Int.subNatNat p n
    push (.coeff (if upper then r else -r) d)
  | _ => throwError "cost_le: couldn't reduce coefficient"

partial def add (b : Bool) (e : Expr) : D Nat := withIncRecDepth do
  if let some i := (← get).cache[(b, e)]? then return i
  let i ← step b e
  modify fun s => {s with cache := s.cache.insert (b, e) i}
  return i
where
  step (b : Bool) (e : Expr) : D Nat := do
    let e ← whnfHeadPred e fun x => do
      let some n := x.getAppFn.constName? | return true
      return n.getPrefix != ``ConeCertificate.Term
    match_expr e with
    | Term.var i => push (.var b (← nat i))
    | Term.const q => coeff b q
    | Term.mul x y => push (.mul (← add b x) (← add b y))
    | Term.inv x => add (!b) x
    | Term.div x y => push (.mul (← add b x) (← add (!b) y))
    | Term.pow x k => push (.pow (← add b x) (← nat k))
    | Term.max x y => push (.lattice true b (← add b x) (← add b y))
    | Term.min x y => push (.lattice false b (← add b x) (← add b y))
    | Term.copy x _ _ => add b x
    | _ => throwError "cost_le: internal error reducing Term"

def addCmp (c : Cmp Expr) : D (Cmp Nat) :=
  return ⟨c.strict, ← add false c.lhs, ← add true c.rhs⟩

abbrev Vec := Array Int

structure Box where
  base : Vec
  xs : Array (Option Vec)

def Box.map (b : Box) (f : Vec → Vec) : Box :=
  ⟨f b.base, b.xs.map (Option.map f)⟩

def Box.cons (b : Box) (v : Option Vec) : Box :=
  {b with xs := #[v] ++ b.xs}

def Box.zero (b : Box) : Vec := Array.replicate b.base.size 0

def Box.extend (b : Box) (center slope : Int) : Box :=
  (b.map (·.push 0)).cons (some ((b.base.map (· * center)).push slope))

def Box.split (b : Box) (i j a c : Nat) : Box :=
  b.map fun v => v.set! j (v[i]! * a + v[j]! * c)

structure Cut where
  i : Nat
  j : Nat
  a : Nat
  b : Nat

def crossing? (v : Vec) : Option Cut := do
  let i ← v.findIdx? (· > 0)
  let j ← v.findIdx? (· < 0)
  let a := v[j]!.natAbs
  let b := v[i]!.natAbs
  let g := a.gcd b
  return ⟨i, j, a / g, b / g⟩

/-- A positive value. Track the first lattice switch crossing inside its computation. -/
structure Pos where
  v : Vec
  cut? : Option Cut

def Pos.add (x y : Pos) : Pos :=
  ⟨x.v.zipWith (·+·) y.v, x.cut? <|> y.cut?⟩

def lattice (isMax upper : Bool) : Option Pos → Option Pos → Option Pos
  | none, y => if isMax then y else none
  | x, none => if isMax then x else none
  | some x, some y =>
    let cut? := x.cut? <|> y.cut? <|> crossing? (x.v.zipWith (·-·) y.v)
    let v :=
      if isMax == upper then x.v.zipWith max y.v
      else if lexGT x.v y.v then y.v else x.v
    some ⟨v, cut?⟩
where
  lexGT (x y : Vec) : Bool := Id.run do
    let mut i := x.size
    while i > 0 do
      i := i - 1
      if x[i]! != y[i]! then return x[i]! > y[i]!
    return false

def evalOp (den : Nat) (box : Box) (vs : Array (Option Pos)) : Op → Option Pos
  | .zero => none
  | .coeff p d =>
    let k := p * (den / d : Nat)
    some ⟨box.base.map (· * k), none⟩
  | .var b i => box.xs[i]!.map fun v => ⟨if b then v else v.map (-·), none⟩
  | .mul x y => do return (← vs[x]!).add (← vs[y]!)
  | .pow x k =>
    if k == 0 then some ⟨box.zero, none⟩
    else vs[x]!.map fun x => {x with v := x.v.map (· * k)}
  | .lattice m b x y => lattice m b vs[x]! vs[y]!

def Dag.eval (d : Dag) (box : Box) (count : Nat) : Array (Option Pos) := Id.run do
  let mut vs := Array.emptyWithCapacity count
  for i in [:count] do
    let v := evalOp d.den box vs d.ops[i]!
    vs := vs.push v
  return vs

inductive Action where
  | fail (k : Nat)
  | prune (k i : Nat)
  | split (c : Cut)
  | stuck

def inspect (k : Nat) (strict : Bool) (x : Pos) : Action :=
  if !x.v.any (· > 0) then
    if strict then .fail k
    else if let some i := x.v.findIdx? (· < 0) then .prune k i
    else cut x.cut?
  else cut (x.cut? <|> crossing? x.v)
where
  cut : Option Cut → Action
   | some c => .split c
   | none => .stuck

def inspectCmp (vs : Array (Option Pos)) (k : Nat) (c : Cmp Nat) : Action :=
  match vs[c.lhs]!, vs[c.rhs]! with
  | none, none => if c.strict then .fail k else .stuck
  | none, some _ => .stuck
  | some _, none => .fail k
  | some x, some y => inspect k c.strict (x.add y)

def Action.priority : Action → Nat
  | .fail _ => 3
  | .prune .. => 2
  | .split .. => 1
  | .stuck => 0

def Action.or (x y : Action) : Action :=
  if y.priority > x.priority then y else x

structure Problem where
  atoms : Array Atom
  d : Dag
  facts : Array (Cmp Nat)
  centers : Array Int

def chooseCenters (d : Dag) (facts : Array (Cmp Nat)) (n : Nat) : Array Int := Id.run do
  if n == 0 || facts.isEmpty then return Array.replicate n 0
  let vs := d.eval ⟨#[1], Array.replicate n (some #[0])⟩ d.ops.size
  let mut cs : Array Int := Array.replicate n 0
  for f in facts do
    if let .var _ i := d.ops[f.lhs]! then
      if let some x := vs[f.rhs]! then cs := cs.set! i x.v[0]!
    if let .var _ i := d.ops[f.rhs]! then
      if let some x := vs[f.lhs]! then cs := cs.set! i (-x.v[0]!)
  return cs

def diagnose (p : Problem) (box : Box) (vs : Array (Option Pos))
    (opp : Cmp Nat) : MessageData := Id.run do
  let den := box.base.foldl (·+·) (0:Int) * p.d.den
  let val (neg : Bool) : Option Vec → MessageData
    | none => "0"
    | some v =>
      let s := v.foldl (·+·) (0:Int)
      let r := ((if neg then -s else s : Int) : Rat) / (den : Rat)
      m!"exp({toString r})"
  let upper := val false (vs[opp.rhs]!.map (·.v))
  let lower := val true (vs[opp.lhs]!.map (·.v))
  let mut msg := m!"cost_le: failed; lhs ≤ {upper}, rhs ≥ {lower}"
  for a in p.atoms, v in box.xs do
    msg := m!"{msg}\n  {a.expr} := {val false v}"
  return msg

/- Introduce variables in reverse order. Then:
* Try to refute immediately or prune, using any constraint.
* Else try to refine at a hyperplane crossing the cone. These are:
  lattice switches in constraints, or the constraint itself.
  Resolve switches child-first so the arguments being compared are
  already affine. A split inserts a ray of equality between two
  conflicting rays, reducing how many rays are strictly to one side.
* If no crossings remain we expect a counterexample: the sum of
  the rays should satisfy all constraints. Indeed with exact arithmetic,
  each nontrivial comparison's directed difference vector should now
  be exact, nonnegative, and nonzero if the comparison is strict.

We include the (negated) goal itself amongst the constraints here.
For splitting we try it last; e.g. if we have constraints bounding a
variable to an interval, we first try to prune away everything outside
the interval. Likewise, when choosing the initial center we try to
use a bound, so the split there lines up with that constraint.
-/
partial def search (p : Problem) (opp : Cmp Nat) (count : Nat)
    (box : Box) (k : Nat) : MetaM Expr := withIncRecDepth do
  Core.checkSystem "cost_le"
  if k > 0 then
    let i := k - 1
    let center := p.centers[i]!
    let z := mkApp2 (mkConst ``Z.mk) (num center.toNat) (num (-center).toNat)
    return mkApp5 (mkConst ``Cert.addVar) (num i) z
      (← search p opp count (box.cons none) i)
      (← search p opp count (box.extend center (-1)) i)
      (← search p opp count (box.extend center 1) i)
  let vs := p.d.eval box count
  let mut action := inspect (p.facts.size + 1) true ⟨box.base, none⟩
  for f in p.facts, i in [:p.facts.size] do
    action := action.or (inspectCmp vs (i + 1) f)
  match action.or (inspectCmp vs 0 opp) with
  | .fail k => return mkApp (mkConst ``Cert.fail) (num k)
  | .prune k i =>
    return mkApp3 (mkConst ``Cert.prune) (num k) (num i)
      (← search p opp count (box.map (·.set! i 0)) 0)
  | .split ⟨i, j, a, b⟩ =>
    if a.log2 + b.log2 > 8000 then throwError "cost_le: split coefficients too large"
    return mkApp6 (mkConst ``Cert.split) (num i) (num j) (num a) (num b)
      (← search p opp count (box.split i j a b) 0)
      (← search p opp count (box.split j i b a) 0)
  | .stuck => throwError (diagnose p box vs opp)
where
  num := mkRawNatLit

def solve (atoms : Array Atom) (fs : Array Assm) (goal : Goal) :
    MetaM (Nat × Array Expr) := do
  let ((facts, cmps), d) ← StateRefT'.run (do
    let facts ← fs.mapM fun f => addCmp f.code
    let cmps ← goal.cmps.mapM fun c => do
      let opp ← addCmp ⟨!c.strict, c.rhs, c.lhs⟩
      return (opp, (← get).ops.size)
    return (facts, cmps)) {}
  let p := {atoms, d, facts, centers := chooseCenters d facts atoms.size : Problem}
  let certs ← cmps.mapIdxM fun i (opp, count) =>
    let go := search p opp count ⟨#[1], #[]⟩ atoms.size
    match goal with
    | .real .. => go
    | .costs .. =>
      let field := if i == 0 then "lo" else if i == 1 then "d" else "k"
      prependError m!"comparing {field}: " go
  return (d.den - 1, certs)

def mkHyps (s env : Expr) (fs : Array Assm) : MetaM (Expr × Expr) := do
  let α := mkConst ``ConeCertificate.Fact
  let mut xs := mkApp (mkConst ``List.nil [.zero]) α
  let mut pf := mkConst ``True.intro
  for f in fs.reverse do
    let x := f.code.fact
    pf := mkApp (← applyProof (mkApp4 (mkConst ``ConeCertificate.cons) s env x xs) f.proof) pf
    xs := mkApp3 (mkConst ``List.cons [.zero]) α x xs
  return (xs, pf)

def prove (target : Expr) (facts : Array Expr) (stops : Array Expr := #[]) :
    MetaM Expr := withDefault do
  let target ← instantiateMVars target
  if target.hasMVar then throwError "cost_le: unresolved metavariables"
  let s ← TFast.getScale
  let stops ← stops.mapM instantiateMVars
  if stops.any (·.hasMVar) then throwError "cost_le: unresolved metavariables"
  let ((goal, fs), state) ← StateRefT'.run (do
    return (← reifyGoal target, ← assumptions facts)) {scale := s, stops}
  let atoms := state.atoms
  let mut vals := #[]
  for a in atoms, i in [:atoms.size] do
    let nn ← nnProof s fs a i
    vals := vals.push (← applyProof (mkApp (mkConst ``ConeCertificate.nn) a.expr) nn)
  let env ← mkListLit (mkConst ``NN) vals.toList
  let (xs, h) ← mkHyps s env fs
  let (d, certs) ← solve atoms fs goal
  let base := match goal with
    | .real c => mkApp (mkConst ``proves) c.fact
    | .costs x y => mkApp2 (mkConst ``costProves) x y
  let k := mkRawNatLit atoms.size
  let fn := mkAppN (mkApp3 base xs k (mkRawNatLit d)) certs
  -- Specialize to the closed certificate; the boolean check is done
  -- by kernel reduction in this auxiliary theorem.
  let fn := Lean.ShareCommon.shareCommon fn
  let type := (← inferType fn).bindingBody!
  let solver ← mkAuxTheorem type (mkApp fn (← mkEqRefl (toExpr true))) (zetaDelta := true)
  let pf := mkApp4 solver s env h (← mkEqRefl k)
  unless ← isDefEq target (← inferType pf) do
    throwError "cost_le: goal mismatch"
  return pf

open Elab Tactic

/-- Compare `Cost`s or nonnegative tropical expressions in ℝ.
`cost_le [h1, ..., hn]` supplies additional real inequalities;
the context is not searched.

* ℝ expressions: `0 1 * / ⁻¹ ^` (ℕ powers), max, min,
  explicit norms/exponentials (as in `tfast` without
  separated parameters), and unknowns.
* Every unknown must be nonnegative (norm or explicit fact
  `constant ≤ atom`, where constant works with `tfast`).
* `Cost` expressions must be explicit: triples, lattice operations,
  scalar multiplication, product, powers, `had`.
* Goal: `≤` (or `<` on ℝ). Facts: `≤` or `<` on ℝ.

Unfolds definitions (default transparency); for atom identification,
tries defeq with instances transparency. Optional
`cost_le (atoms := [x,y]) [h1,...]` tries stopping at the
given ℝ expressions (requires nonnegativity as for other atoms).
Try it if over-unfolding hidden formulas.

Like `tfast`, only for modest expressions and numbers. Exponential
in number of atoms (aim 0-2, maybe 3). Adds an auxiliary theorem
containing the kernel check.

Example:
```
example (x : ℝ) (hx : 0 ≤ x) :
    Cost.onlyLow x ≤ Tactic.Cost.const (max 1 (x^2)) := by
  cost_le [hx]
```
-/
syntax &"cost_le" (" (" &"atoms" " := " "[" term,* "]" ")")? (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| cost_le $[(atoms := [$as_,*])]? $[[$fs,*]]?) => withMainContext do
  let facts ← match fs with
    | none => pure #[]
    | some ts => ts.getElems.mapM fun t => elabTerm t none
  let stops ← match as_ with
    | none => pure #[]
    | some ts => ts.getElems.mapM fun t => elabTerm t (mkConst ``Real)
  closeMainGoalUsing `cost_le fun target _ => prove target facts stops

end HarmonicTransfer.ConeSearch

end

end OAI.MathematicalPhysics.NavierStokes
