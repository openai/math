module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove.ExteriorBaseZMoveCore
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Implementation of `zdiff`

For usage, see `ZDiff`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

/-! ## Helpers -/

section
variable [Zoom] {X m n A : Type} {E : m → Type}
variable {x v : X}

section
variable [Sub X] [Prices X] [Arcs X]

theorem holPi [Finite m] [∀ i, Arcs (E i)]
    {f : X → ∀ i, E i} (h : ∀ i, HolAt (fun x => f x i) x) : HolAt f x :=
  holAt_pi_iff.mpr h

theorem holMatrix [Finite m] [Arcs A]
    {f : X → Matrix m n A} (h : ∀ i, HolAt (fun x => f x i) x) : HolAt f x :=
  holPi h

theorem holRow [Arcs A] {f : X → Matrix m n A} (h : HolAt f x) (i) :
    HolAt (fun x => f x i) x :=
  HolAt.apply (F := fun x i => f x i) h i

theorem rewriteHol [Arcs A] {f g : X → A} (e : ∀ x, f x = g x) (h : HolAt g x) : HolAt f x :=
  (funext e).symm ▸ h

theorem atHol [Arcs A] {f : X → A} {y : X} (h : HolAt f y) (e : x = y) : HolAt f x :=
  e.symm ▸ h

end

variable [Add X] [SMul K X]

theorem difPi [Finite m] [∀ i, Sub (E i)] [∀ i, SMul K (E i)] [∀ i, Prices (E i)]
    {f : X → ∀ i, E i} {a : ∀ i, E i}
    (h : ∀ i, HasDifZ (fun x => f x i) x v (a i)) : HasDifZ f x v a :=
  hasDifZ_pi_iff.mpr h

variable [Sub A] [SMul K A] [Prices A]

theorem difMatrix [Finite m] {f : X → Matrix m n A} {a : m → n → A}
    (h : ∀ i, HasDifZ (fun x => f x i) x v (a i)) :
    HasDifZ f x v (Matrix.of a) :=
  difPi h

theorem rewriteDif {f g : X → A} {a : A}
    (e : ∀ x, f x = g x) (h : HasDifZ g x v a) : HasDifZ f x v a :=
  (funext e).symm ▸ h

end

meta section

open Lean Meta Elab Tactic
open ZRead (Key key? pre Param synth ground)
open ZMove (unify Source Hint tidy)

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff.match

/-! ## Queries -/

inductive Mode
  | hol
  | dif
  deriving Inhabited, BEq

/-- A HolAt goal or the input of a HasDifZ calculation. -/
structure Query where
  mode : Mode
  z : Expr
  X : Expr
  A : Expr
  ins : Array Expr
  f : Expr
  x : Expr
  v : Expr := .sort .zero
  deriving Inhabited

/-- The output of a solved query. The `value` is used only for derivative
queries. -/
structure Result where
  value : Expr
  proof : Expr
  deriving Inhabited

def Query.structArgs (q : Query) : Array Expr :=
  match q.mode with
  | .hol => #[q.X, q.A, q.ins[0]!, q.ins[1]!, q.z, q.ins[2]!, q.ins[3]!]
  | .dif => #[q.z, q.X, q.A] ++ q.ins

def Query.expr (q : Query) : Expr :=
  let args := q.structArgs ++ #[q.f, q.x]
  match q.mode with
  | .hol => mkAppN (mkConst ``HolAt) args
  | .dif => mkAppN (mkConst ``difZ) (args.push q.v)

def Query.type (q : Query) (a : Expr) : Expr :=
  match q.mode with
  | .hol => q.expr
  | .dif => mkAppN (mkConst ``HasDifZ) (q.structArgs ++ #[q.f, q.x, q.v, a])

def Query.helperArgs (q : Query) : Array Expr :=
  let args := #[q.z, q.X, q.A, q.x]
  let args := if q.mode == .dif then args.push q.v else args
  args ++ q.ins ++ #[q.f]

partial def parse? (type : Expr) : MetaM (Option (Query × Expr)) :=
    withReducible <| withIncRecDepth do
  let type ← whnfCore type
  match_expr type with
  | HolAt X A b p z r s f x =>
    return some (⟨.hol, z, X, A, #[b, p, r, s], f, x, .sort .zero⟩, .sort .zero)
  | HasDifZ z X A b c p r s f x v a =>
    return some (⟨.dif, z, X, A, #[b, c, p, r, s], f, x, v⟩, a)
  | _ =>
    if let some t ← unfoldDefinition? type then parse? t
    else return none

def parse (type : Expr) : MetaM (Query × Expr) := do
  let some r ← parse? type | throwError "expected HolAt or HasDifZ, got{indentExpr type}"
  return r

def ofDif? (e : Expr) : MetaM (Option Query) := do
  match_expr e with
  | difZ z X A b c p r s f x v =>
    return some ⟨.dif, z, X, A, #[b, c, p, r, s], f, x, v⟩
  | _ => return none

def Query.body (q : Query) (y : Expr) : MetaM Expr :=
  ZMove.head (mkApp q.f y)

/-! ## Rules -/

structure Rule where
  mode : Option Mode -- none for rewrites
  source : Source
  priority : Nat := 0
  deriving Inhabited

abbrev Rules := Std.HashMap Key (List Rule)

def Rules.cons (rs : Rules) (k : Key) (r : Rule) : Rules :=
  rs.alter k (fun l => some (r :: l.getD []))

initialize ext : SimpleScopedEnvExtension (Key × Rule) Rules ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun rs (k, r) =>
      rs.alter k (fun l => some ((r :: l.getD []).mergeSort fun a b => b.priority ≤ a.priority))
  }

def ruleKey? (type : Expr) (rewrite : Bool) : MetaM (Option (Key × Option Mode)) := do
  let lctx ← getLCtx
  let o ← forallTelescope type fun _ t => do
    if rewrite then
      if let some (_, e, _) := t.eq? then
        let e ← ZMove.head e
        return (key? e).map (·, none)
    let some (p, _) ← parse? t | return none
    withLocalDeclD `x p.X fun x => do
      return (key? (← p.body x)).map (·, some p.mode)
  return o.filter fun (k, _) => match k.head with
    | .var i => lctx.contains i
    | _ => true

def ruleKey (type : Expr) : MetaM (Key × Option Mode) := do
  if let some k ← ruleKey? type true then return k
  throwError "expected rule with fixed head symbol:{indentExpr type}"

/-- Register a rule for the `zdiff` tactic; prefer the local or scoped
attribute. See module `ZDiff`. -/
scoped syntax (name := zdiffAttr) "zdiff" (ppSpace prio)? : attr
attribute [macro zdiffAttr] Attributes.qualified

initialize Attributes.register {
  name := ``zdiffAttr
  descr := "differentiation rule"
  add := fun decl stx kind => do
    let priority ← getAttrParamOptPrio stx[1]
    let (k, m) ← MetaM.run' do ruleKey (← getConstInfo decl).type
    ext.add (k, ⟨m, .decl decl, priority⟩) kind
}

/-! ## Candidates

A partially instantiated rule (or rule plus composition theorem,
etc.). The input query has been matched. There can be derivative
output metavariables, determined by recursively building the proofs
of the premises.
-/

structure Candidate extends Result where
  params : Array Param
  mismatch : Bool := false
  deriving Inhabited

def checkInsts (ps : Array Param) : MetaM Unit := do
  for ⟨m, bi⟩ in ps do
    if bi.isInstImplicit && !(← m.isAssigned) then
      throwError "couldn't infer {mkMVar m} : {← m.getType}"

def groundSynth (ps : Array Param) : MetaM Unit := do
  for ⟨m, bi⟩ in ps do
    if bi.isInstImplicit && !(← m.isAssignedOrDelayedAssigned) then
      let t ← instantiateMVars (← m.getType)
      if !t.hasMVar then
        if let .some e ← trySynthInstance t then
          ZMove.assign m e

def unifyP (p t : Expr) : MetaM Unit := do
  unify (← instantiateMVars p) t

/-- Final unification. Doing this last helps with, e.g., operations
inherited from a typeclass parameter not directly given in the target. -/
def finish (p q : Query) (ps : Array Param) : MetaM Unit := do
  if !(← instantiateMVars p.A).hasExprMVar then
    -- Reuse instances already present in the goal.
    for a in p.ins, b in q.ins do
      if a.isMVar then unify a b
  groundSynth ps
  synth ps
  checkInsts ps
  unifyP p.z q.z
  unifyP p.X q.X
  unifyP p.A q.A
  for a in p.ins, b in q.ins do unifyP a b
  unless ← isDefEq (← instantiateMVars p.f) q.f do
    -- Also allows head normalization, e.g. of Function.uncurry
    withLocalDeclD `x q.X fun x => do
      unify (← p.body x) (← q.body x)
  unifyP p.x q.x
  unifyP p.v q.v
  ground p.expr

/-- Cheap mismatch test for types with known head. -/
def compatible (p t : Expr) : MetaM Bool := do
  if let .const a _ := p.getAppFn then
    if t.isAppOf a then return true
    if let .const a _ := (← whnf p).getAppFn then
      return (← whnf t).isAppOf a
  return true

/-- As well as matching at the head, require syntactically matching
head for a coerced map when specified. -/
def preBody (b t : Expr) : MetaM Unit := do
  if b.isAppOf ``DFunLike.coe && t.isAppOf ``DFunLike.coe &&
      b.getAppNumArgs >= 5 && t.getAppNumArgs >= 5 then
    if let .const n _ := (← ZMove.head (b.getArg! 4)).getAppFn then
      unless (← ZMove.head (t.getArg! 4)).isAppOf n do
        throwError "different map heads"
  ZMove.preBody b t

def direct (p q : Query) (ps : Array Param) : MetaM Unit := do
  unify p.z q.z
  unify p.X q.X
  -- Result type may involve pattern variables (projection to a
  -- dependent component), so don't try to unify that first.
  unless ← compatible p.A q.A do throwError "result type mismatch"
  withLocalDeclD `x q.X fun x => do
    let b ← p.body x
    let t ← q.body x
    if b.isAppOfArity ``HSMul.hSMul 6 && t.isAppOfArity ``HSMul.hSMul 6 then
      unless ← compatible (b.getArg! 0) (t.getArg! 0) do throwError "scalar type mismatch"
    if b.isApp && (key? b).isSome && key? b == key? t then
      -- Especially for rules about fixed parameters.
      for u in b.getAppArgs, v in t.getAppArgs do
        if u.isMVar && v.containsFVar x.fvarId! then throwError "argument should be constant"
    preBody b t
  pre p.A q.A
  pre p.x q.x
  if q.mode == .dif then pre p.v q.v
  finish p q ps

/-! ### Composition

Match an outer HolAt lemma against a subexpression within the
query. The instantiation also discovers the inner function; use a tuple of
metavariables (shared matcher with `zmove`).
-/

def compose (p q : Query) (pr : Expr) (ps : Array Param) : MetaM Candidate := do
  -- Find the input tuple
  unify p.z q.z
  let (x, b) ← withLocalDeclD `x p.X fun x => do return (x, ← tidy (← p.body x))
  let k ← ZMove.tuple q.X x b p.X []
  withLocalDeclD `x q.X fun x => do
    preBody (← tidy (← p.body (mkApp k x))) (← q.body x)
  pre p.A q.A
  let y := mkApp k q.x
  pre p.x y
  synth ps
  checkInsts ps
  ground k
  ground p.expr

  -- Plug into the appropriate composition rule.
  let hol := q.mode == .hol
  let (cp, t, xs) ← ZMove.openRule (mkConst (if hol then ``HolAt.comp else ``HasDifZ.comp))
  let (inner, outer) :=
    let a := xs.back!.id
    let b := xs[xs.size-2]!.id
    if hol then (a, b) else (b, a)
  let (i, _) ← parse (← inner.getType)
  let (o, _) ← parse (← outer.getType)
  let (r, val) ← parse t
  unify i.z q.z
  unify i.X q.X
  unify i.A p.X
  unify o.A p.A
  unify i.x q.x
  if !hol then unify i.v q.v
  unify i.f k
  unify o.f p.f
  finish r q xs
  let p' := { p with x := y }
  unify o.expr p'.expr

  -- If needed, add a point equality.
  if ← isDefEq p.x y then
    ZMove.assign outer pr
    return { proof := cp, value := val, params := ps ++ xs }
  else
    let e ← mkFreshExprMVar (mkApp3 (mkConst ``Eq [1]) p.X y p.x)
    ZMove.assign outer (mkAppN (mkConst ``atHol) (p'.helperArgs ++ #[p.x, pr, e]))
    return { proof := cp, value := val, mismatch := true
             params := (ps ++ xs).push ⟨e.mvarId!, .default⟩ }

/-! ### Rewrites -/

def rewrite (q : Query) (e : Expr) (extra : Nat) : MetaM Candidate := do
  let (f, h) ← withLocalDeclD `x q.X fun x => do
    let body ← q.body x
    let t := body.getBoundedAppFn extra
    let args := body.getBoundedAppArgs extra
    let (pr, r, ps) ← ZMove.openRule e
    let some (_, lhs, rhs) := r.eq? | throwError "expected rewrite"
    preBody (← ZMove.head lhs) t
    synth ps
    unify (← ZMove.head lhs) t
    ground pr
    ground r
    let h ← withDefault <| args.foldlM mkCongrFun (← instantiateMVars pr)
    let f ← mkLambdaFVars #[x] (mkAppN (← instantiateMVars rhs) args)
    return (f, ← mkLambdaFVars #[x] h)
  let (n, v, tail) ← if q.mode == .dif then do
      let v ← mkFreshExprMVar q.A
      pure (``rewriteDif, v, #[v])
    else pure (``rewriteHol, .sort .zero, #[])
  let m ← mkFreshExprMVar ({ q with f }.type v)
  return {
    proof := mkAppN (mkConst n) (q.helperArgs ++ #[f] ++ tail ++ #[h, m])
    value := v
    params := #[⟨m.mvarId!, .default⟩]
  }

/-! ## Rule selection -/

def attempt (label : String) (x : MetaM Candidate) : MetaM (Option Candidate) := do
  try return some (← commitIfNoEx x)
  catch ex =>
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff.match] "{label}: {ex.toMessageData}"
    return none

def Rule.relevant (q : Query) (r : Rule) : Bool :=
  q.mode == .dif || r.mode != some .dif

def tryRule (q : Query) (r : Rule) (extra : Nat) : MetaM (Option Candidate) := do
  let e ← r.source.proof
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff.match] "trying: {e}"
  let some m := r.mode | attempt "rewrite" (rewrite q e extra)
  let (pr, t, ps) ← ZMove.openRule e
  let (p, val) ← parse t
  if q.mode == m then
    let d ← attempt "direct" do
      direct p q ps
      return { proof := pr, value := val, params := ps }
    if d.isSome then return d
  if m == .hol && !p.X.isMVar then
    attempt "compose" (compose p q pr ps)
  else return none

def fromDecl (q : Query) (hol dif : Name) : MetaM (Option Candidate) :=
  tryRule q { mode := q.mode, source := .decl (if q.mode == .dif then dif else hol) } 0

/-- Exact arity first. Prefer exact point matches within that arity.
Then rewrites of shorter prefix. -/
def rules? (rs : Rules) (q : Query) (k : Key) : MetaM (Option Candidate) := do
  for j in [:k.arity+1] do
    let mut mismatch := none
    for r in rs.getD { k with arity := k.arity - j } [] do
      if (j == 0 || r.mode.isNone) && r.relevant q then
        if let some cand ← tryRule q r j then
          trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff.match] "matched (exact: {!cand.mismatch})"
          if !cand.mismatch then return some cand
          if mismatch.isNone then mismatch := some cand
    if mismatch.isSome then return mismatch
  return none

def intro? (q : Query) : MetaM (Option Candidate) := do
  let a ← withReducible (whnf q.A)
  if a.isAppOf ``Matrix then
    fromDecl q ``holMatrix ``difMatrix
  else if a.isForall then
    fromDecl q ``holPi ``difPi
  else return none

def index? (q : Query) : MetaM (Option Candidate) := do
  let o ← withLocalDeclD `x q.X fun x => do
    let .app f a ← q.body x | return none
    if a.hasAnyFVar (· == x.fvarId!) then return none
    return some (← ZRead.isMatrix (← inferType f))
  match o with
  | some true => fromDecl q ``holRow ``HasDifZ.rowM
  | some false => fromDecl q ``HolAt.apply ``HasDifZ.apply
  | none => return none

def longer (rs : Rules) (q : Query) (k : Key) : Bool :=
  rs.any fun l entries =>
    l.head == k.head && k.arity < l.arity && entries.any (·.relevant q)

def peek (q : Query) : MetaM (Expr × Expr) :=
  withLocalDeclD `x q.X fun x => do return (x, ← q.body x)

def unfoldQuery? (q : Query) : MetaM (Option Query) :=
  withLocalDeclD `x q.X fun x => do
    if let some e ← ZRead.unfold? (← q.body x) then
      return some { q with f := ← tidy (← mkLambdaFVars #[x] e) }
    return none

structure Context where
  rules : Rules
  lctx : LocalContext
  insts : LocalInstances
  xs : Array Expr := #[]
  path : List Expr := []

/-- Including the most recent binder identifies the whole context:
all extensions use fresh variables. -/
structure CacheKey where
  last : Option Expr
  query : Expr
  deriving Hashable, BEq

structure State where
  tidyCache : Std.HashMap ExprStructEq Expr := {}
  exactCache : Std.HashMap CacheKey (Option Candidate) := {}
  resultCache : Std.HashMap CacheKey Result := {}
  goals : Array MVarId := #[]
  goalCache : Std.HashMap Expr Expr := {}

abbrev M := StateRefT State MetaM

/-- β and cancel explicit product projections in intermediate results.
Shared cache so we can call it at each node. -/
partial def clean (e : Expr) : M Expr := do
  if let some v := (← get).tidyCache[(⟨e⟩ : ExprStructEq)]? then return v
  let v ← withIncRecDepth do
    checkSystem "zdiff clean"
    match e with
    | .app f a =>
      let f ← clean f
      let a ← clean a
      let e' := e.updateApp! f a
      if e'.isHeadBetaTarget then return ← clean e'.headBeta
      if a.isAppOfArity ``Prod.mk 4 then
        if f.isAppOfArity ``Prod.fst 2 then return a.getArg! 2
        if f.isAppOfArity ``Prod.snd 2 then return a.getArg! 3
      return e'
    | .lam _ d b _ => return e.updateLambdaE! (← clean d) (← clean b)
    | .forallE _ d b _ => return e.updateForallE! (← clean d) (← clean b)
    | .letE _ t a b _ => return e.updateLetE! (← clean t) (← clean a) (← clean b)
    | .mdata _ a => return e.updateMData! (← clean a)
    | .proj _ _ a => return e.updateProj! (← clean a)
    | _ => return e
  modify fun s => { s with tidyCache := s.tidyCache.insert ⟨e⟩ v }
  return v

def Context.key (c : Context) (q : Query) : CacheKey :=
  ⟨c.xs.back?, q.expr⟩

/-- Candidate at current or smaller arity. Committed once found;
no backtracking within recursive search. Cached candidates are
consumed at most once (in building the cached result for the key);
indexing lookahead only tests for their presence. -/
partial def select (c : Context) (q : Query) : M (Option Candidate) :=
    withIncRecDepth do
  checkSystem "zdiff select"
  let key := c.key q
  if let some r := (← get).exactCache[key]? then return r
  let r ← pick c q
  modify fun s => { s with exactCache := s.exactCache.insert key r }
  return r
where
  pick (c : Context) (q : Query) : M (Option Candidate) := do
    let (x, b) ← peek q
    if !b.hasAnyFVar (· == x.fvarId!) then
      let s ← fromDecl q ``HolAt.const ``HasDifZ.const
      if s.isSome then return s
    if b == x then return ← fromDecl q ``HolAt.id ``HasDifZ.id
    let some k := key? b | return none
    let r ← rules? c.rules q k
    if r.isSome then return r
    if b.getAppFn != x &&
        !(List.range k.arity).any (fun n => c.rules.contains { k with arity := n }) then
      return none
    if let some idx ← index? q then
      let m := idx.params[idx.params.size-2]!.id
      let (p, _) ← parse (← clean (← instantiateMVars (← m.getType)))
      ground p.expr
      let (_, f) ← peek p
      if f.getAppNumArgs < k.arity then
        if (← select c p).isSome then return some idx
    return none

/-! ## Proof construction -/

def Context.extend (c : Context) (xs : Array Expr) : MetaM Context := do
  if xs.isEmpty then return c
  let mut rs := c.rules
  for x in xs do
    let t ← instantiateMVars (← inferType x)
    ground t
    if let some (k, m) ← ruleKey? t false then
      rs := rs.cons k { mode := m, source := .hint ⟨#[], x⟩ }
  return { c with rules := rs, xs := c.xs ++ xs }

def emit (c : Context) (t : Expr) (first := false) : M Expr := do
  let t ← instantiateMVars (← mkForallFVars c.xs (← instantiateMVars t))
  ground t
  if t.hasAnyFVar (fun i => !c.lctx.contains i) then
    throwError "zdiff: bad binder dependencies"
  let s ← get
  let e ←
    if let some e := s.goalCache[t]? then pure e
    else
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff] "emitting goal: {t}"
      let e ← mkFreshExprMVarAt c.lctx c.insts t .syntheticOpaque
      modify fun s => { s with
        goalCache := s.goalCache.insert t e
        goals := if first then #[e.mvarId!] ++ s.goals else s.goals.push e.mvarId! }
      pure e
  return mkAppN e c.xs

def side (c : Context) (t : Expr) : M Expr := do
  ground t
  for x in c.xs.reverse do
    if (← inferType x) == t then return x
  emit c t

def eq (ty a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [1]) ty a b

def mismatch? (c : Context) (q : Query) (v a : Expr) (first : Bool) :
    M (Option Expr) := do
  if ← isDefEq a v then return none
  ground a
  return some (← emit c (eq q.A v a) first)

/-- Adjust a solution to a required output. This also instantiates
output metavariables under binders (the equations should be patterns). -/
def adapt (c : Context) (q : Query) (a : Expr) (r : Result) (first : Bool) :
    M Expr := do
  if q.mode == .hol then return r.proof
  let some e ← mismatch? c q r.value a first | return r.proof
  let i := q.ins
  return mkAppN (mkConst ``HasDifZ.congr_value)
    #[q.A, q.z, q.X, i[0]!, i[1]!, q.x, q.v, i[2]!, i[3]!, i[4]!, q.f, r.value, a, r.proof, e]

def assign (m : MVarId) (e : Expr) : MetaM Unit := do
  if ← m.isAssignedOrDelayedAssigned then throwError "zdiff: unexpected assignment"
  unless ← m.checkedAssign e do throwError "zdiff: couldn't assign proof"

mutual
partial def solve (c : Context) (q : Query) : M Result := withIncRecDepth do
  checkSystem "zdiff solve"
  let key := c.key q
  if let some r := (← get).resultCache[key]? then return r
  ground key.query
  if c.path.contains key.query then
    throwError "zdiff: rule loop at{indentExpr key.query}"
  let r ← withTraceNode `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff (fun _ => return m!"solving: {key.query}") do
    let c' := { c with path := key.query :: c.path }
    if let some cand ← select c q then return ← build c' cand
    let (_, b) ← peek q
    if let some k := key? b then
      if b.isLambda || longer c.rules q k then
        if let some cand ← intro? q then return ← build c' cand
    if let some p ← unfoldQuery? q then
      return ← solve c' p
    if !c.path.isEmpty then
      if q.mode == .hol then return ⟨.sort .zero, ← emit c q.expr⟩
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff] "no dif rule; trying via HolAt"
      if let some cand ← fromDecl q ``HolAt.id ``ArcTheory.hasDifZ then
        return ← build c' cand
    throwError "zdiff: no rule for{indentExpr key.query}"
  modify fun s => { s with resultCache := s.resultCache.insert key r }
  return r

partial def build (c : Context) (cand : Candidate) : M Result := do
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff] "rule: {cand.proof.getAppFn}"
  -- Recursive premises first. If one reads an output from another,
  -- it should come later.
  for p in cand.params do
    unless ← p.id.isAssigned do
      let t ← instantiateMVars (← p.id.getType)
      if ← isProp t then
        let e ← forallTelescope (← clean t) fun xs t => do
          let some (q, a) ← parse? t | return none
          let c ← c.extend xs
          let r ← solve c q
          let pr ← adapt c q a r false
          return some (← mkLambdaFVars xs pr)
        if let some pr := e then assign p.id pr
  for p in cand.params do
    unless ← p.id.isAssigned do
      let t ← clean (← instantiateMVars (← p.id.getType))
      unless ← isProp t do
        throwError "zdiff couldn't infer {mkMVar p.id} : {t}"
      assign p.id (← side c t)
  let v ← clean (← instantiateMVars cand.value)
  ground v
  return ⟨v, ← instantiateMVars cand.proof⟩
end

/-- Turn the HasDifZ proof into an equality. -/
def equality (q : Query) (r : Result) : MetaM Expr := do
  let (pr, _, ps) ← ZMove.openRule (mkConst ``HasDifZ.difZ)
  let m := ps.back!.id
  let (p, v) ← parse (← m.getType)
  unify p.z q.z
  unify p.X q.X
  unify p.A q.A
  -- Use premise instances where directly provided.
  unify p.ins[0]! q.ins[0]!
  unify p.ins[1]! q.ins[1]!
  unify p.ins[3]! q.ins[3]!
  unify p.ins[4]! q.ins[4]!
  unify v r.value
  finish p q ps
  assign m r.proof
  instantiateMVars pr

def solveType (c : Context) (type : Expr) : M Expr := do
  let type ← clean (← instantiateMVars type)
  ground type
  forallTelescope type fun xs t => do
    let c ← c.extend xs
    let e ←
      if let some (q, a) ← parse? t then
        adapt c q a (← solve c q) true
      else if let some (_, lhs, a) := t.eq? then
        let some q ← ofDif? lhs | throwError "expected difZ on left hand side"
        let r ← solve c q
        let h ← equality q r
        if let some e ← mismatch? c q r.value a true then
          pure (mkApp6 (mkConst ``Eq.trans [1]) q.A lhs r.value a h e)
        else pure h
      else throwError "zdiff: expected HolAt, HasDifZ, or `difZ ... = ...`"
    mkLambdaFVars xs e

def init (hints : Array Hint) : MetaM Context := do
  let mut rules := ext.getState (← getEnv)
  for h in hints.reverse do
    let t ← instantiateMVars (← inferType h.e)
    ground t
    let (k, m) ← ruleKey t
    rules := rules.cons k { mode := m, source := .hint h }
  return { rules, lctx := ← getLCtx, insts := ← getLocalInstances }

def finalize (pr : Expr) (s : State) : MetaM Expr := do
  let pr ← instantiateMVars pr
  for m in ← getMVarsNoDelayed pr do
    unless s.goals.contains m do throwError "zdiff: unresolved metavariable {mkMVar m}"
  return pr

def solveGoal (g : MVarId) (hints : Array Hint) : MetaM (List MVarId) :=
    g.withContext <| withTransparency .implicit do
  let type ← instantiateMVars (← g.getType)
  let (pr, s) ← (solveType (← init hints) type).run {}
  if s.goalCache.contains type then throwError "zdiff made no progress"
  assign g (← finalize pr s)
  return s.goals.toList

def calculate (lhs : Expr) (hints : Array Hint) : MetaM (Result × List MVarId) :=
    withTransparency .implicit do
  let lhs ← tidy (← instantiateMVars lhs)
  let some q ← ofDif? lhs | throwError "zdiff: expected difZ"
  let (r, s) ← (solve (← init hints) q).run {}
  if lhs == r.value then throwError "zdiff made no progress"
  let h ← equality q r
  return (⟨r.value, ← finalize h s⟩, s.goals.toList)

/-- Prove `HolAt`, `HasDifZ`, or a formula `difZ ... = ...`, by
symbolic differentiation. Can leave goals (e.g. that the calculated
derivative equals the requested one). -/
scoped syntax "zdiff" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| zdiff $[[$hs,*]]?) => withMainContext do
  let hints ← hs.mapM fun hs => hs.getElems.mapM fun h => do ZMove.elabHint h
  let goals ← solveGoal (← getMainGoal) (hints.getD #[])
  replaceMainGoal goals

/-- Calculate `difZ`. See tactic `zdiff`. -/
scoped syntax "zdiff" (" [" term,* "]")? : conv

elab_rules : conv
| `(conv| zdiff $[[$hs,*]]?) => withMainContext do
  let hints ← hs.mapM fun hs => hs.getElems.mapM fun h => do ZMove.elabHint h
  let (r, gs) ← calculate (← Conv.getLhs) (hints.getD #[])
  Conv.updateLhs r.value r.proof
  replaceMainGoal ((← getMainGoal) :: gs)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff
