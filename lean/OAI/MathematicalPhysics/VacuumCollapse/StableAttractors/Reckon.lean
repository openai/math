module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public meta import Lean.Meta.Tactic.Intro
public meta import Lean.Meta.Tactic.Apply
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.ScopedEnvExtension
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Reckoning with prices in differential algebras

Core of `reckon`, used in the Canon calculation.

Like `est`, this is an engine for syntax-directed proof search of estimates,
using inference rules. Unlike `est`, the prices (real exponents) can be
constrained both ways: parent-to-child and child-to-parent. We do this
by asking only for the qualitative structure to be determined up front;
we collect real constraints, find a solution by (a simple form of)
symbolic linear programming, then prove all of our work by `price`.

We use this not just for costs but also `RateLink`s, to transfer expressions
e.g. to a quotient ring at some tolerance. Rules for `RateLink`s can be
automatically used to infer costs too. So we can take advantage of the
Einstein polynomial algebra's parametricity library.

The search phase (`Search.visit`) is top-down in the proof tree, depth-first; the price
phase (`Prices.infer`) sees all the remaining arithmetic constraints. Meta definitions
here are tactic implementation, not intended as stable API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reckon

set_option autoImplicit false
public section

open Lean Meta

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- Zero differential; for inducing a `RateLink` from any `Worth`. -/
@[expose]
def idle (R : Type) [CommRing R] : Diff (Fin 4) R where
  D _ _ := 0
  add _ _ _ := (zero_add _).symm
  mul _ _ _ := by rw [zero_mul, mul_zero, zero_add]
  swap _ _ _ := rfl

theorem idleSlope (W : Worth R) : W.Slope 0 (idle R) :=
  fun _ _ _ _ => W.zero'

meta section

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reckon

/-! ## Rule shapes and indexing -/

inductive Lift
  | regular
  | idle
  | slope
  deriving Inhabited

structure Key where
  /-- Head symbol of goal predicate. -/
  pred : Name
  /-- Head symbol of subject to estimate in `RateLink.rel` or `Worth.pay`, if available.
  In a rule, anonymous for wildcard. -/
  head : Name := .anonymous
  deriving Inhabited, Hashable, BEq

structure Rule (α : Type) where
  val : α
  priority : Nat
  lift : Lift := .regular
  deriving Inhabited

abbrev Rules (α : Type) := PersistentHashMap Key (List (Rule α))

def Rules.add {α} (i : Rules α) (k : Key) (r : Rule α) : Rules α :=
  i.insert k (r :: i.findD k [])

inductive Entry where
  | unfold (n : Name)
  | rule (k : Key) (r : Rule Name)
  | relax (pred n : Name)
  deriving Inhabited

structure RulesState where
  opens : NameSet := {}
  rules : Rules Name := {}
  relax : NameMap Name := {}
  deriving Inhabited

initialize ruleExt : SimpleScopedEnvExtension Entry RulesState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st => fun
      | .unfold n => { st with opens := st.opens.insert n }
      | .rule k r => { st with rules := st.rules.add k r }
      | .relax p n => { st with relax := st.relax.insert p n }
  }

/-- Head βζ reduction with annotation stripping, but no projection or local fvar reduction. -/
partial def head (e : Expr) : Expr :=
  let e := e.consumeMData
  match e.getAppFn with
  | .mdata _ f => head (mkAppN f e.getAppArgs)
  | .letE _ _ v b _ => head (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .lam .. => if e.isApp then head e.headBeta else e
  | _ => e

/-- The two kinds of scalar goals, in a common slot order. -/
structure ScalarGoal where
  /-- P.rel or W.pay -/
  ledger : Expr
  price : Expr
  subject : Expr
  /-- Present in rel -/
  rhs : Option Expr

def ScalarGoal.expr (g : ScalarGoal) : Expr :=
  let t := mkApp2 g.ledger g.price g.subject
  if let some y := g.rhs then mkApp t y else t

def scalar? (t : Expr) : Option ScalarGoal :=
  let read (f : Expr) (rhs : Option Expr) :=
    some (⟨f.appFn!.appFn!, f.appFn!.appArg!, f.appArg!, rhs⟩ : ScalarGoal)
  if t.isAppOfArity ``Worth.pay 6 then read t none
  else if t.isAppOfArity ``RateLink.rel 14 then read t.appFn! t.appArg!
  else none

/-- Convert a self-link application back to a cost goal. -/
def selfCost (e : Expr) : Expr := Id.run do
  let some g := scalar? e | return e
  let some _ := g.rhs | return e
  let link := head g.ledger.appArg!
  unless link.isAppOfArity ``Worth.Slope.link 8 do return e
  return mkApp6 (mkConst ``Worth.pay)
    (link.getArg! 0) (link.getArg! 1) (link.getArg! 2) (link.getArg! 6)
    g.price g.subject

/-- Head unfolding for goal/hyp types using explicit tags. Works with loose variables. -/
partial def exposeHead (e : Expr) : CoreM Expr := do
  let e := selfCost (head e)
  let .const n us := e.getAppFn | return e
  unless (ruleExt.getState (← getEnv)).opens.contains n ||
    n == ``RateLink.vec || n == ``Worth.vec do return e
  let info ← getConstInfo n
  let some v := info.value? | return e
  let v := v.instantiateLevelParams info.levelParams us
  withIncRecDepth <| exposeHead (mkAppN v e.getAppArgs)

partial def expose (ty : Expr) : CoreM Expr := do
  let ty ← exposeHead ty
  if ty.isForall then
    return ty.updateForallE! ty.bindingDomain! (← expose ty.bindingBody!)
  return ty

def headName (e : Expr) : Name :=
  match (head e).getAppFn with
  | .const n _ => n
  | .fvar i => i.name
  | _ => .anonymous

def goalKey (t : Expr) : Key :=
  { pred := headName t
    head := ((scalar? t).map (headName ·.subject)).getD .anonymous }

def keyOfType (ty : Expr) : CoreM Key := do
  return goalKey (← expose ty).getForallBody

/-- Inference rule. Optionally add a copy converting the lemma from a rate-link
transfer rule to a cost rule:

* `lift`: specialize the link to the trivial self link (Fin 4 derivatives).
* `slope`: instead specialize to self link induced by a `Slope` premise;
  this requires the differential to be determined.
-/
scoped syntax (name := reckon_rule) &"reckon_rule" (ppSpace (&"lift" <|> &"slope"))? (ppSpace prio)? : attr
attribute [macro reckon_rule] Attributes.qualified

scoped syntax (name := reckon_relax) &"reckon_relax" : attr
attribute [macro reckon_relax] Attributes.qualified

scoped syntax (name := reckon_unfold) &"reckon_unfold" : attr
attribute [macro reckon_unfold] Attributes.qualified

initialize Attributes.register {
  name := ``reckon_unfold
  descr := "unfold goal or subject for reckon"
  add := fun n _ k => ruleExt.add (.unfold n) k
}

def addRule (n : Name) (p : Nat) (lift : Lift) (k : AttributeKind) : CoreM Unit := do
  let key ← keyOfType (← getConstInfo n).type
  ruleExt.add (.rule key ⟨n, p, .regular⟩) k
  if let .regular := lift then return
  unless key.pred == ``RateLink.rel do throwError "expected RateLink rule"
  ruleExt.add (.rule ⟨``Worth.pay, key.head⟩ ⟨n, p, lift⟩) k

initialize Attributes.register {
  name := ``reckon_rule
  descr := "inference rule for reckon"
  add := fun n stx k => do
    let p ← getAttrParamOptPrio stx[2]
    let lift :=
      if stx[1].getNumArgs == 0 then Lift.regular
      else if stx[1][0][0].isToken "lift" then Lift.idle else Lift.slope
    addRule n p lift k
}

initialize Attributes.register {
  name := ``reckon_relax
  descr := "weakening rule for reckon"
  add := fun n _ k => do
    let key ← keyOfType (← getConstInfo n).type
    ruleExt.add (.relax key.pred n) k
}

scoped syntax (name := reckon_link) &"reckon_link" : attr
attribute [macro reckon_link] Attributes.qualified

initialize aliasExt : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := fun s n => s.insert n }

initialize Attributes.register {
  name := ``reckon_link
  descr := "unfold relation aliases for reckon"
  add := fun n _ k => aliasExt.add n k
}

namespace Search

/-- Context-local rules; all entries built from terms in the current local context. -/
abbrev Local := Rules Expr

def Local.add (l : Local) (f : Expr) : MetaM Local := do
  let ty ← instantiateMVars (← inferType f)
  if ty.hasExprMVar then return l
  return Rules.add l (← keyOfType ty) ⟨f, 10000, .regular⟩

def localRules (extra : Array Expr) (useHyps : Bool) : MetaM Local := do
  let mut l : Local := {}
  if useHyps then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      l ← Local.add l d.toExpr
  extra.foldlM Local.add l

abbrev Handle := Rule (Expr ⊕ Name)

def Handle.get (h : Handle) : MetaM Expr :=
  match h.val with
  | .inl e => pure e
  | .inr n => mkConstWithFreshMVarLevels n

def rules (l : Local) (k : Key) : CoreM (List Handle) := do
  let st := ruleExt.getState (← getEnv)
  let keys := k :: (if k.head.isAnonymous then [] else [{ k with head := .anonymous }])
  let rs : List Handle := keys.flatMap fun j =>
    ((l.findD j []).map fun r => ⟨.inl r.val, r.priority, r.lift⟩) ++
    ((st.rules.findD j []).map fun r => ⟨.inr r.val, r.priority, r.lift⟩)
  return rs.mergeSort fun a b => a.priority ≥ b.priority

/-- Also try a version of the relation goal after peeling a definitional
alias. Only when the alias is literally defined to have another relation as
its field, so no proof needed. -/
def peeled (g : ScalarGoal) : MetaM (Array Expr) := do
  let j := g.ledger.getAppNumArgs - 1 -- ledger record argument; rel/pay first field of record
  let proj := headName g.ledger
  let ctor := if g.rhs.isSome then ``RateLink.mk else ``Worth.mk
  let mut ledgers := #[]
  let mut cur := g.ledger
  for _ in [:4] do
    let link := head cur.appArg!
    unless (aliasExt.getState (← getEnv)).contains (headName link) do break
    let link ← withDefault <| whnf link
    unless link.isAppOf ctor && j < link.getAppNumArgs do break
    let field := head ((link.getArg! j).eta)
    unless field.isAppOfArity proj (j+1) do break
    cur := field
    ledgers := ledgers.push cur
  return ledgers

def variants (t : Expr) : MetaM (Array Expr) := do
  let some g := scalar? t | return #[t]
  let mut ts := #[t]
  for p in ← peeled g do
    ts := ts.push { g with ledger := p }.expr
  return ts

/-- Same predicate; match arguments in order, including ledger strictly.
Definitional matching only at standard `.implicit` transparency. -/
def matchSpine (outTy target : Expr) : MetaM Bool := do
  let xs := outTy.getAppArgs
  let ys := target.getAppArgs
  if xs.size != ys.size then return false
  unless ← isDefEq outTy.getAppFn target.getAppFn do return false
  for x in xs, y in ys do
    unless ← isDefEq x y do return false
  return true

def cfg (c : Meta.Config) : Meta.Config := { c with
  transparency := .implicit
  foApprox := true
  quasiPatternApprox := true
}

/-- To use a general RateLink rule for costs, match it at a self-link goal
(definitionally the same goal), and enforce that the subject and image
expressions agree. Normalize any resulting self-link premises in `expose`.
-/
def asLink (target : Expr) (lift : Lift) : MetaM (Expr × Array Expr) := do
  if let .regular := lift then return (target, #[])
  let #[r, c, a, w, b, x] := target.getAppArgs | throwError "expected Worth price goal"
  let (s, new) ←
    if let .idle := lift then
      pure (mkApp4 (mkConst ``idleSlope) r c a w, #[])
    else
      let idx ← mkFreshExprMVar (mkSort 1)
      let D ← mkFreshExprMVar (mkApp3 (mkConst ``Diff) idx r c)
      let d ← mkFreshExprMVar (mkConst ``Real)
      let s ← mkFreshExprMVar (mkAppN (mkConst ``Worth.Slope) #[idx, r, c, a, w, d, D])
      pure (s, #[s])
  let ts ← inferType s
  let #[idx, _, _, _, _, d, D] := ts.getAppArgs | throwError "expected slope"
  let link := mkAppN (mkConst ``Worth.Slope.link) #[r, c, a, idx, d, D, w, s]
  return (mkAppN (mkConst ``RateLink.rel) #[idx, r, r, c, c, a, a, d, D, D, link, b, x, x], new)

structure Step where
  rule : Expr
  proof : Expr
  hyps : Array MVarId

/-- After matching, synthesize any instances that are still unknown,
and give remaining proof premises. Data parameters should eventually be
assigned by processing the proof premises (including their real constraints).
-/
def pending? (ms : Array Expr) (inst : Array BinderInfo) : MetaM (Option (Array MVarId)) := do
  for m in ms, i in inst do
    if i.isInstImplicit && !(← m.mvarId!.isAssigned) then
      let .some e ← trySynthInstance (← instantiateMVars (← inferType m)) | return none
      unless ← isDefEq m e do return none
  let mut hyps := #[]
  for m in ms do
    unless ← m.mvarId!.isAssigned do
      if ← isProp (← inferType m) then
        hyps := hyps.push m.mvarId!
  return some hyps

def step? (target : Expr) (handle : Handle) : MetaM (Option Step) := do
  let state ← saveState
  let f ← handle.get
  let type ← expose (← instantiateMVars (← inferType f))
  let (goal, extra) ← asLink target handle.lift
  let (mvs, infos, t) ← forallMetaTelescope type
  let goals ← variants goal
  let rules ← variants t
  let backup ← saveState
  for lhs in rules do
    for rhs in goals do
      if ← withConfig cfg (matchSpine lhs rhs) then
        if let some hyps ← pending? (mvs ++ extra) infos then
          return some ⟨f, mkAppN f mvs, hyps⟩
      backup.restore
  state.restore
  return none

def Step.assign (g : MVarId) (r : Step) : MetaM Unit := do
  trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reckon] "{← g.getType}: rule {r.rule}"
  if (← g.isAssigned) || (← g.isDelayedAssigned) then throwError "dependent goal"
  unless ← g.checkedAssign r.proof do throwError "assignment failed"

def relax? (g : MVarId) (goal : Expr) : MetaM (MVarId × Array MVarId) := do
  let key := goalKey goal
  let some n := (ruleExt.getState (← getEnv)).relax.find? key.pred | return (g, #[])
  let some r ← step? goal ⟨.inr n, 0, .regular⟩ | throwError "could not relax with {n}"
  let some p := r.hyps[0]? | throwError "bad relax rule"
  r.assign g
  return (p, r.hyps.extract 1)

partial def choose (l : Local) (target : Expr) : MetaM Step := withIncRecDepth do
  let rs ← rules l (goalKey target)
  for h in rs do
    if let some r ← step? target h then return r
  if let some g := scalar? target then
    let x := head g.subject
    if (ruleExt.getState (← getEnv)).opens.contains (headName x) then
      let some z ← withDefault <| unfoldDefinition? x | throwError "failed unfolding {x}"
      let mut g := { g with subject := head z }
      if let some y := g.rhs then
        let y := head y
        if headName y == headName x then
          if let some z' ← withDefault <| unfoldDefinition? y then
            g := { g with rhs := some (head z') }
      return ← choose l g.expr
  throwError "no reckon rule ({rs.length} rules declined): {target}"

def price? (goal : Expr) : Option (Expr × Expr × Bool) :=
  match_expr goal with
  | Eq ty a b => if ty.isConstOf ``Real then some (a, b, true) else none
  | LE.le ty _ a b => if ty.isConstOf ``Real then some (a, b, false) else none
  | _ => none

/-- Ledger predicates encountered via aliases along this path of
the proof, in priority order, each pair (unfolded alias, original alias). -/
abbrev Aliases := List (Expr × Expr)

/-- Recover an alias in scalar goals downstream of a rule that used
its unfolding, so the more specific ledger can keep being available.
Matching is spine-strict at instances transparency; no assignments.
-/
def restoreAlias (a : Aliases) (goal : Expr) : MetaM (Expr × Aliases) := do
  let some g := scalar? goal | return (goal, a)
  let w := g.ledger
  for (v, p) in a do
    if p == w then return (goal, a)
    if ← withNewMCtxDepth <| withConfig cfg <| matchSpine w v then
      return ({ g with ledger := ← instantiateMVars p }.expr, a)
  let mut a := a
  for v in ← peeled g do a := (v, w) :: a
  return (goal, a)

/-- Top-down proof construction. No rule backtracking after an initial
match. The remaining arithmetic goals will be solved at once.
-/
partial def visit (l : Local) (g : MVarId) (depth : Nat := 0) (a : Aliases := []) :
    StateRefT (Array MVarId) MetaM Unit := withIncRecDepth <| g.withContext do
  checkSystem "reckon"
  if depth > 96 then throwError "reckoning too deep (cycling rules?)"
  if ← g.isAssigned then return
  let ty ← expose (← instantiateMVars (← g.getType))
  if ty.isForall then
    let p ← g.replaceTargetDefEq ty
    let (xs, q) ← p.introN ty.getNumHeadForalls
    let l ← q.withContext <| xs.foldlM (fun s i => s.add (mkFVar i)) l
    return ← visit l q (depth+1) a
  if (price? ty).isSome then
    let g ← g.replaceTargetDefEq ty
    modify fun a => a.push g
    return
  let (g, side) ← relax? g ty
  let goal ← expose (← instantiateMVars (← g.getType))
  let (goal, a) ← restoreAlias a goal
  let r ← choose l goal
  r.assign g
  for h in r.hyps ++ side do visit l h (depth+1) a

end Search

/-! ## Price interpolation

We now choose prices satisfying (in context) the collected arithmetic
constraints. This is based on simple symbolic Fourier-Motzkin elimination:

* Isolate a variable in each constraint, producing lower and upper bounds.
* Take each lower/upper pair and propagate its bound consistency
  recursively.
* Having solved, take a max (or min, either works) of a variable's bounds.
  If equal bounds forced, prefer the simpler solution.

All we really need is candidate solutions; certification is independent,
by `price`. Assume linear constraints on the unknown real prices (which
are exactly the as yet unsolved real metavariables). Constants may be
arbitrary expressions.

To avoid a naïve FM blowup, we merge parallel constraints (combining
their constant terms by min or max). Thus it costs little to propagate
constraints across a subtree connected by just one variable.

This also generally works with local parameters arising under sums,
but need care to ensure bound expressions aren't chosen out of scope;
we bias for in-scope solutions and order variables newer-first, which
tends to eliminate locals first. Of course there's no guarantee that the solutions
will be in scope or that the constraints will meet our expectations.
-/
namespace Prices

/-- Sparse linear forms, descending IDs, nonzero coefficients. -/
abbrev Form := List (Nat × Rat)

namespace Form

partial def add : Form → Form → Form
  | [], ys => ys
  | xs, [] => xs
  | (i, q) :: xs, (j, r) :: ys =>
    if i > j then (i, q) :: add xs ((j, r) :: ys)
    else if i < j then (j, r) :: add ((i, q) :: xs) ys
    else
      let s := q+r
      if s == 0 then add xs ys else (i, s) :: add xs ys

def neg (x : Form) : Form :=
  x.map fun (i, q) => (i, -q)

def scale (x : Form) (r : Rat) : Form :=
  if r == 1 then x else if r == 0 then [] else x.map fun (i, q) => (i, q*r)

def sub (x y : Form) : Form := x.add y.neg

partial def common : Form → Form → Form
  | (i, q) :: xs, (j, r) :: ys =>
    if i > j then common xs ((j, r) :: ys)
    else if i < j then common ((i, q) :: xs) ys
    else if q == r then (i, q) :: common xs ys else common xs ys
  | _, _ => []

def number (q : Rat) : Form := if q == 0 then [] else [(0, q)]

def numeric? : Form → Option Rat
  | [] => some 0
  | [(0, q)] => some q
  | _ => none

end Form

structure Poly where
  /-- Linear form in price metavariables indexed by their decl index. -/
  vars : Form
  /-- Linear form in constants (real atoms with no price metavariables).
  Atom 0 denotes one. -/
  val : Form
  deriving BEq, Inhabited, Hashable

def Poly.add (x y : Poly) : Poly := ⟨x.vars.add y.vars, x.val.add y.val⟩
def Poly.scale (x : Poly) (r : Rat) : Poly := ⟨x.vars.scale r, x.val.scale r⟩
def Poly.neg (x : Poly) : Poly := ⟨x.vars.neg, x.val.neg⟩

def Poly.num? (x : Poly) := if x.vars.isEmpty then x.val.numeric? else none

structure Generated where
  text : Expr
  size : Nat := 1
  /-- Approximate scope (local free variables). -/
  fvars : Array FVarId := #[]
  deriving Inhabited

open Qq

def bin (op : Expr) (x y : Generated) : Generated where
  text := op.beta #[x.text, y.text]
  size := x.size + y.size + 1
  fvars := y.fvars.foldl (fun a i => if a.contains i then a else a.push i) x.fvars

def zero : Generated := { text := q((0 : ℝ)) }
def one : Generated := { text := q((1 : ℝ)) }

def negated (x : Generated) : Generated :=
  { x with text := Expr.beta q(fun x : ℝ => -x) #[x.text], size := x.size+1 }

def number (n : Nat) : Generated :=
  if n == 0 then zero else if n == 1 then one else
  if n == 2 then { text := q((2 : ℝ)) }
  else { text := Expr.beta q(fun n : ℕ => (n : ℝ)) #[toExpr n] }

structure Table where
  names : Std.HashMap Expr Nat
  atoms : Array Generated
  vars : Std.TreeMap Nat MVarId
  cache : Std.HashMap Expr Poly := {}
  deriving Inhabited

def Table.empty : Table := ⟨{}, #[one], {}, {}⟩

abbrev M := StateRefT Table MetaM

def atom (e : Generated) : M Form := do
  if e.size > 10000 then throwError "FM bounds too large"
  if let some i := (← get).names[e.text]? then return [(i, 1)]
  let i := (← get).atoms.size
  modify fun s => { s with names := s.names.insert e.text i, atoms := s.atoms.push e }
  return [(i, 1)]

def reprTerm (t : Table) (i : Nat) (n d : Nat) : Generated := Id.run do
  let mut x := t.atoms[i]!
  if i == 0 then
    x := number n
  else if n != 1 then
    x := bin q(fun a b : ℝ => a*b) (number n) x
  if d != 1 then x := bin q(fun a b : ℝ => a/b) x (number d)
  return x

def reprForm (t : Table) (x : Form) : Generated := Id.run do
  let mut result := zero
  let mut first := true
  for (i, q') in x.reverse do
    let e := reprTerm t i q'.num.natAbs q'.den
    result :=
      if first then (if q' < 0 then negated e else e)
      else if q' < 0 then bin q(fun a b : ℝ => a-b) result e
      else bin q(fun a b : ℝ => a+b) result e
    first := false
  return result

/-- Combine two constants by max/min; pull out any identical terms to
limit duplication. -/
def join (upper : Bool) (x y : Form) : M Form := do
  if x == y then return x
  if let some r := (x.sub y).numeric? then
    return if upper == decide (r < 0) then x else y
  let c := x.common y
  let op := if upper then (q(fun a b : ℝ => min a b) : Expr)
    else q(fun a b : ℝ => max a b)
  let u ← get
  let m ← atom (bin op (reprForm u (x.sub c)) (reprForm u (y.sub c)))
  return c.add m

/-- Internal node types also expected to be syntactically real, with
ordinary operations (as for price). -/
partial def parse (input : Expr) : M Poly := withIncRecDepth do
  checkSystem "reckon"
  let e := head input
  if let some x := (← get).cache[e]? then return x
  let x ← go e
  modify fun s => { s with cache := s.cache.insert e x }
  return x
where
  fallback (e : Expr) : M Poly := do
    if e.hasExprMVar then throwError
      "reckon: nonlinear or undetermined term involving a metavariable in price: {e}"
    let v ← atom { text := e, fvars := (collectFVars {} e).fvarIds }
    return ⟨[], v⟩
  go (e : Expr) : M Poly := do
    if let .mvar m := e then
      if ← m.isDelayedAssigned then throwError "reckon: delayed price variable: {m}"
      let i := (← m.getDecl).index
      modify fun s => { s with vars := s.vars.insert i m }
      return ⟨[(i, 1)], []⟩
    let real a := Expr.isConstOf a ``Real
    let numeric r : Poly := ⟨[], Form.number r⟩
    match_expr e with
    | OfNat.ofNat _ n _ =>
      if let some n := n.rawNatLit? then return numeric n
    | Nat.cast _ _ n =>
      if let some n := n.numeral? <|> n.rawNatLit? then return numeric n
    | Neg.neg _ _ x => return (← parse x).neg
    | HAdd.hAdd a b _ _ x y =>
      if real a && real b then return (← parse x).add (← parse y)
    | HSub.hSub a b _ _ x y =>
      if real a && real b then return (← parse x).add (← parse y).neg
    | HMul.hMul a b _ _ x y =>
      if real a && real b then
        let x ← parse x
        let y ← parse y
        if let some s := x.num? then return y.scale s
        if let some s := y.num? then return x.scale s
    | HDiv.hDiv a b _ _ x y =>
      if real a && real b then
        if let some s := (← parse y).num? then return (← parse x).scale s⁻¹
    | _ => pure ()
    fallback e

structure Bounds where
  lower : Array Poly := #[]
  upper : Array Poly := #[]
  deriving Inhabited

abbrev Pending := Std.HashMap Nat Bounds

/-- Queue a constraint poly ≤ 0. -/
def constrain (s : Pending) (p : Poly) : Pending :=
  match p.vars with
  | [] => s
  | (i, c) :: tail =>
    let rhs := Poly.scale ⟨tail, p.val⟩ (-c⁻¹)
    let b := s.getD i {}
    if c < 0 then s.insert i { b with lower := b.lower.push rhs }
    else s.insert i { b with upper := b.upper.push rhs }

/-- Merge parallel bounds (those with equal terms involving variables). -/
def merge (upper : Bool) (xs : Array Poly) : M (Array Poly) := do
  if xs.size < 2 then return xs
  let mut seen : Std.HashMap Form Nat := {}
  let mut out : Array Poly := #[]
  for x in xs do
    checkSystem "reckon"
    if let some k := seen[x.vars]? then
      let y ← join upper out[k]!.val x.val
      out := out.set! k { x with val := y }
    else
      seen := seen.insert x.vars out.size
      out := out.push x
  return out

/-- A common bound forces a variable: prefer to use as a pivot. -/
def pivot? {α} [BEq α] [Hashable α] (lower upper : Array α) : Option α := Id.run do
  let some x := lower[0]? | return none
  if upper.isEmpty then return none
  if lower.size == 1 then return upper.find? (· == x)
  let xs := lower.foldl (init := ({} : Std.HashSet α)) fun s x => s.insert x
  return upper.find? xs.contains

def project (s : Pending) (b : Bounds) : M Pending := do
  if b.lower.isEmpty || b.upper.isEmpty then return s
  let mut s := s
  if let some p := pivot? b.lower b.upper then
    for l in b.lower do s := constrain s (l.add p.neg)
    for u in b.upper do s := constrain s (p.add u.neg)
    return s
  let lower ← merge false b.lower
  let upper ← merge true b.upper
  if lower.size * upper.size > 500 then throwError "too many FM constraints"
  for l in lower do
    for u in upper do s := constrain s (l.add u.neg)
  return s

def eliminate (s : Pending) : M Pending := do
  let mut s := s
  for i in (← get).vars.keysArray.reverse do
    checkSystem "reckon"
    if let some b := s[i]? then s ← project s b
  return s

abbrev Values := Std.HashMap Nat Form

def Poly.eval (s : Values) (p : Poly) : Form :=
  p.vars.foldl (init := p.val) fun acc (i, c) => acc.add ((s.getD i []).scale c)

def inScope (t : Table) (lctx : LocalContext) (x : Form) : Bool :=
  x.all fun (i, _) => t.atoms[i]!.fvars.all lctx.contains

def options (lctx : LocalContext) (s : Values) (ps : Array Poly) : M (Array Form × Bool) := do
  let mut seen : Std.HashSet Form := {}
  let mut out := #[]
  let mut ok := true
  for p in ps do
    checkSystem "reckon"
    let x := p.eval s
    if !seen.contains x then
      seen := seen.insert x
      if inScope (← get) lctx x then out := out.push x else ok := false
  return (out, ok)

def pick (s : Values) (lctx : LocalContext) (b : Bounds) : M Form := do
  let (lower, L) ← options lctx s b.lower
  let (upper, U) ← options lctx s b.upper
  if let some x := pivot? lower upper then return x
  -- Prefer the max of lower bounds; also consider min of uppers. Prefer
  -- sides without any dropped (out of scope) bounds; prefer to avoid
  -- unnecessarily large expressions. With no usable bounds try zero.
  let size (t : Table) (ps : Array Form) :=
    ps.foldl (init := ps.size) fun n p =>
      p.foldl (init := n) fun n (i, _) => n + t.atoms[i]!.size + 1
  let t ← get
  let useUpper := !upper.isEmpty &&
    (lower.isEmpty || (!L && U) || (L == U && size t lower > 4 * size t upper))
  let ps := if useUpper then upper else lower
  let some x := ps[0]? | return []
  (ps.extract 1).foldlM (join useUpper) x

def reconstruct (bounds : Pending) : M Unit := do
  let mut s : Values := {}
  for (i, m) in (← get).vars do
    checkSystem "reckon"
    let v ← pick s (← m.getDecl).lctx (bounds.getD i {})
    s := s.insert i v
    let e := reprForm (← get) v
    m.withContext do
      unless e.fvars.all (← getLCtx).contains do throwError "out-of-scope FM term"
      trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reckon] "{mkMVar m} := {e.text}"
      unless ← isDefEq (mkMVar m) e.text do throwError "failed price assignment"

def infer (goals : Array MVarId) : M Unit := do
  let mut s : Pending := {}
  for g in goals do
    let ty ← instantiateMVars (← g.getType)
    if ty.hasExprMVar then
      let some (a, b, eq) := Search.price? ty | throwError "expected price goal"
      let p ← g.withContext do return (← parse a).add (← parse b).neg
      s := constrain s p
      if eq then s := constrain s p.neg
  reconstruct (← eliminate s)

end Prices

/-- Price proof for one residual constraint. -/
def certificate (ty : Expr) (extra : Array Expr) (only : Bool) : MetaM Expr := do
  trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reckon] "certify: {ty}"
  let some (a, b, eq) := Search.price? ty | throwError "expected price goal"
  if ty.hasExprMVar then throwError "unresolved price constraint: {ty}"
  if ← withReducible (isDefEq a b) then
    if eq then return ← mkEqRefl a
    return ← mkAppM ``le_refl #[a]
  try Price.prove ty extra { only }
  catch ex => throwError "could not certify arithmetic, goal {ty}: {ex.toMessageData}"

def solve (g : MVarId) (extra : Array Expr) (only : Bool) : MetaM Unit :=
  withAssignableSyntheticOpaque do
    let gs ← g.withContext do
      let l ← Search.localRules extra (!only)
      return (← (Search.visit l g).run #[]).2
    Prices.infer gs |>.run' Prices.Table.empty
    let mut cache : Std.HashMap Expr Expr := {}
    for p in gs do
      if ← p.isAssigned then continue
      p.checkNotAssigned `reckon
      let ty ← instantiateMVars (← p.getType)
      let h ← p.withContext do
        if let some h := cache[ty]? then
          let l ← getLCtx
          if !h.hasExprMVar && !h.hasAnyFVar (!l.contains ·) then return h
        certificate ty extra only
      unless ← p.withContext (p.checkedAssign h) do throwError "price certificate assignment failed"
      cache := cache.insert ty h
    let proof ← instantiateMVars (mkMVar g)
    if proof.hasExprMVar then throwError "unresolved parameters in reckoning: {proof}"
    let ty ← instantiateMVars (← g.getType)
    if ty.hasExprMVar then throwError "did not fill goal parameters: {ty}"

open Lean.Elab Lean.Elab.Tactic

/-- Inference for rates. -/
scoped syntax &"reckon" (ppSpace &"only")? (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| reckon $[only%$tok]? $[[$extra,*]]?) =>
  withMainContext do
    let terms := if let some ex := extra then ex.getElems else #[]
    let facts ← terms.mapM fun t => withRef t do
      let h ← instantiateMVars (← Tactic.elabTerm t none)
      if h.hasExprMVar then throwError "expected fully elaborated extra fact"
      return h
    let g ← getMainGoal
    solve g facts tok.isSome
    replaceMainGoal []

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reckon
