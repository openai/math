module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Implementation of the `zread` tactic

See module `ZRead` for usage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead

set_option autoImplicit false

open Ultra
open scoped ComplexConjugate
open Lean Meta Elab Tactic

public section

-- Structural constructors for lambdas

theorem pi_intro {ι : Type} {A R : ι → Type} [∀ i, Reps (A i) (R i)]
    {a : ∀ i, A i} {r : Hy (∀ i, R i)}
    (h : ∀ i, Reads (a i) (r i)) : Reads a r := h

theorem matrix_intro {m n A R : Type} [Reps A R]
    {a : Matrix m n A} {r : Hy (Matrix m n R)}
    (h : ∀ i j, Reads (a i j) (r i j)) : Reads a r := h

-- Also need row projection with one index

theorem matrix_row {m n A R : Type} [Reps A R]
    {a : Matrix m n A} {r : Hy (Matrix m n R)}
    (h : Reads a r) (i : m) : Reads (a i) (r i) := h i

theorem matrix_index {n A R : Type} {m : ℕ} [Reps A R]
    {a : Matrix (Fin m) n A} {r : Hy (Matrix (Fin m) n R)}
    {i : Fin m} {j : Hy (Fin m)}
    (h : Reads a r) (k : Reads i j) : Reads (a i) (r j) := by
  have h' : Reads (fun t => a t) (fun t => r t) := h
  exact h'.index k

meta section

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.match

/-- The primitive goal is `Reads s r`. Model goals expand to universally
quantified reading goals. -/
structure Goal where
  A : Expr
  R : Expr
  inst : Expr
  sem : Expr
  raw : Expr
  deriving Inhabited, Hashable, BEq

def Goal.toExpr (g : Goal) : Expr :=
  mkApp5 (mkConst ``Reads) g.A g.R g.inst g.sem g.raw

structure Model where
  A : Expr
  R : Expr
  B : Expr
  S : Expr
  instA : Expr
  instB : Expr
  sem : Expr
  dom : Expr
  deriving Inhabited

def Model.type (m : Model) (raw : Expr) : Expr :=
  mkAppN (mkConst ``ModelsOn) #[m.A, m.B, m.R, m.S, m.instA, m.instB, m.sem, raw, m.dom]

def Model.args (m : Model) : Array Expr :=
  #[m.A, m.R, m.B, m.S, m.instA, m.instB, m.dom, m.sem]

def Model.lift (m : Model) (r h : Expr) : Expr :=
  mkAppN (mkConst ``ModelsOn.lifts) (m.args ++ #[r, h])

def Model.get (m : Model) (h : Expr) : Expr × Expr :=
  (mkAppN (mkConst ``LiftsOn.model) (m.args.push h),
   mkAppN (mkConst ``LiftsOn.models) (m.args.push h))

inductive Spec
  | reads (g : Goal)
  | model (m : Model) (raw? : Option Expr)
  deriving Inhabited

partial def spec? (e : Expr) : MetaM (Option Spec) := withReducible <| withIncRecDepth do
  let e ← whnfCore e
  match_expr e with
  | Reads A R i s r => return some <| .reads ⟨A, R, i, s, r⟩
  | Reps.Reads A R i s r => return some <| .reads ⟨A, R, i, s, r⟩
  | ModelsOn A B R S i j f r u => return some <| .model ⟨A,R,B,S,i,j,f,u⟩ (some r)
  | LiftsOn A B R S i j f u => return some <| .model ⟨A,R,B,S,i,j,f,u⟩ none
  | _ =>
    if let some e ← unfoldDefinition? e then spec? e
    else return none

inductive Head
  | const (n : Name)
  | var (id : FVarId)
  | lam
  deriving Inhabited, BEq, Hashable

structure Key where
  head : Head
  arity : Nat
  deriving Inhabited, BEq, Hashable

def key? (e : Expr) : Option Key := do
  let h ← match e.getAppFn with
    | .const n _ => some <| Head.const n
    | .fvar id => some <| .var id
    | .lam .. => some .lam
    | _ => none
  return ⟨h, e.getAppNumArgs⟩

/-- Key normalization. β, and cancel explicit product projections.
Don't generally delta-reduce operations on the nose. -/
partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  let e ← withReducible <| withConfig (fun c => { c with zetaDelta := false }) (whnfCore e)
  if (e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd) && e.getAppNumArgs ≥ 3 then
    let args := e.getAppArgs
    let p ← head args[2]!
    if p.isAppOfArity ``Prod.mk 4 then
      return ← head (mkAppRange (p.getArg! (if e.isAppOf ``Prod.fst then 2 else 3))
        3 args.size args)
  return e

def ruleKey? (type : Expr) : MetaM (Option Key) := do
  let outer ← getLCtx
  let k ← forallTelescope type fun _ t => do
    match ← spec? t with
    | some (.reads g) => return key? (← head g.sem)
    | some (.model m _) => withLocalDeclD `a m.A fun a => do
      return key? (← head (mkApp m.sem a))
    | none => return none
  return k.filter fun key =>
    match key.head with
    | .var id => outer.contains id
    | _ => true

def ruleKey (type : Expr) : MetaM Key := do
  if let some k ← ruleKey? type then return k
  throwError "expected rule for Reads/ModelsOn/LiftsOn with fixed head symbol:{indentExpr type}"

/-- Global/scoped rules. -/
structure Entry where
  key : Key
  decl : Name
  priority : Nat
  deriving Inhabited

abbrev Table := Std.HashMap Key (List Entry)

initialize ext : SimpleScopedEnvExtension Entry Table ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun t e => t.alter e.key fun es =>
      some ((e :: es.getD []).mergeSort (fun a b => b.priority ≤ a.priority))
  }

/-- Register a reading rule. See tactic `zread`. For rules intended only
locally or privately, use the local attribute. -/
scoped syntax (name := zreadAttr) "zread" (ppSpace prio)? : attr
attribute [macro zreadAttr] Attributes.qualified

initialize Attributes.register {
  name := ``zreadAttr
  descr := "reading rule"
  add := fun decl stx kind => do
    let priority ← getAttrParamOptPrio stx[1]
    let key ← MetaM.run' do
      ruleKey (← getConstInfo decl).type
    ext.add ⟨key, decl, priority⟩ kind
}

/-! ### Matching

First, relatively syntactic matching of non-instance arguments. That usually
already determines the remaining arguments together with typeclass inference
and the out-parameter `R` of `Reps A R`. Finally we check matching using Lean
unification (instances transparency).

This order helps with e.g. matching the operation `+` of the (yet-to-be-found)
additive-group instance against the one written in the target.
-/

private def unify (e f : Expr) : MetaM Unit := do
  unless ← isDefEq e f do
    throwError "could not match{indentExpr e}\nwith{indentExpr f}"

/-- Preliminary assignment. Here `p` is a pattern with metavariables; `t`
the target. Has no completeness requirement. -/
partial def pre (p t : Expr) : MetaM Unit := withIncRecDepth do
  unless p.hasMVar do return
  let p ← head p
  let t ← head t
  unless p.hasMVar do return

  if let .mvar m := p.getAppFn then
    -- Patterns like ?f i, or semi-patterns like ?f i a. If the last
    -- argument isn't a new bound variable, assume explicit application.
    if let .app f a := p then
      let lctx := (← m.getDecl).lctx
      let a ← head a
      unless a.isFVar && !(lctx.contains a.fvarId!) do
        if let .app g b := t then
          pre f g
          pre a b
          return
    discard <| isDefEq p t
    return
  if let .lam _ d b _ := p then
    if let .lam _ D B _ := t then
      if ← isDefEq d D then
        withLocalDeclD `x D fun x => pre (b.instantiate1 x) (B.instantiate1 x)
    return

  if p.isApp && (key? p).isSome && key? p == key? t then
    pre p.getAppFn t.getAppFn
    let mut ty ← inferType p.getAppFn
    for a in p.getAppArgs, b in t.getAppArgs do
      if let .forallE _ _ body bi := ty then
        unless bi.isInstImplicit do pre a b
        ty := body
      else pre a b
    return
  discard <| isDefEq p t

structure Param where
  id : MVarId
  bi : BinderInfo
  deriving Inhabited

def params (xs : Array Expr) (bis : Array BinderInfo) : Array Param :=
  xs.zipWith (fun x bi => ⟨x.mvarId!, bi⟩) bis

def synth (ps : Array Param) : MetaM Unit := do
  for _ in [:ps.size+1] do
    let mut progress := false
    let mut all := true
    for ⟨m, bi⟩ in ps do
      if bi.isInstImplicit && !(← m.isAssigned) then
        let t ← instantiateMVars (← m.getType)
        if let .some e ← trySynthInstance t then
          unify (mkMVar m) e
          progress := true
        else all := false
    if all || !progress then break

/-- Fill a model input with a tuple of metavariables. An extra attempt when
model application fails: can match e.g. `f (?p.1) (?p.2)` against `f x y`. -/
partial def tuple (type : Expr) (seq : Bool) (depth := 5) : MetaM Expr := withIncRecDepth do
  let leaf := mkFreshExprMVar (if seq then mkApp (mkConst ``Hy [1]) type else type)
  if depth == 0 then return ← leaf
  match_expr ← withReducible <| whnf type with
  | Prod A B =>
    let x ← tuple A seq (depth - 1)
    let y ← tuple B seq (depth - 1)
    let pair := mkApp2 (mkConst ``Prod.mk [.zero,.zero]) A B
    if seq then
      return mkLambda `i .instImplicit (mkConst ``UIdx)
        (mkApp2 pair (mkApp x (mkBVar 0)) (mkApp y (mkBVar 0)))
    return mkApp2 pair x y
  | _ => leaf

structure Candidate where
  proof : Expr
  pat : Goal
  params : Array Param
  input : Option (Expr × Expr)
  deriving Inhabited

def prepareModel (m : Model) (r? : Option Expr) (proof : Expr) (ps : Array Param)
    (eta seq : Bool) : MetaM Candidate := do
  let (r,proof) := match r? with
    | some r => (r, proof)
    | none => m.get proof
  let type ← withDefault <| unfoldDefinition (m.type r)
  let (xs,bis,t) ← forallMetaTelescope type
  if eta then
    unify xs[0]! (← tuple m.A false)
    if seq then unify xs[2]! (← tuple m.R true)
  let some (.reads g) ← spec? t | throwError "expected expansion to Reads"
  return ⟨mkAppN proof xs, g, ps ++ params xs bis, some (xs[0]!, xs[2]!)⟩

def preRaw (p t : Expr) : MetaM Unit :=
  withLocalDeclD `i (mkConst ``UIdx) fun i => pre (mkApp p i) (mkApp t i)

def ground (e : Expr) : MetaM Unit := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "matching left metavariables in{indentExpr e}"

/-- Cheap negative tests before any typeclass inference. Particularly
important on overloaded coercions like DFunLike.coe. -/
def filterShape (p g : Goal) : MetaM Unit := do
  if let .const n _ := p.A.getAppFn then
    if g.A.getAppFn.constName? != some n then
      let a ← withReducible <| whnf p.A
      let b ← withReducible <| whnf g.A
      if let .const n _ := a.getAppFn then
        if !b.isAppOf n then throwError "different type heads"
  if g.sem.isAppOf ``DFunLike.coe then
    let e ← head p.sem
    if e.isAppOf ``DFunLike.coe && e.getAppNumArgs >= 5 && g.sem.getAppNumArgs >= 5 then
      let h ← head (e.getArg! 4)
      if let .const n _ := h.getAppFn then
        if !(← head (g.sem.getArg! 4)).isAppOf n then throwError "different map heads"
  if g.sem.isAppOfArity ``OfNat.ofNat 3 then
    let e ← head p.sem
    if e.isAppOfArity ``OfNat.ofNat 3 then
      if let .lit l := e.getArg! 1 then
        if let .lit r := g.sem.getArg! 1 then
          if l != r then throwError "different literals"

def Candidate.finish (c : Candidate) (g : Goal) (fixed : Bool) : MetaM Candidate := do
  let p := c.pat
  filterShape p g
  pre p.sem g.sem
  if fixed then preRaw p.raw g.raw
  -- result type can infer type vars, e.g. fst
  pre p.A g.A
  synth c.params
  unify p.A g.A
  unify p.R g.R
  unify p.inst g.inst
  unify p.sem g.sem
  ground p.sem
  if fixed then unify p.raw g.raw
  if let some (a,r) := c.input then
    ground a
    if fixed then ground r
  -- in synthesis mode, each unresolved non-proof argument must have
  -- a chance of being determined during recursion.
  let r ← instantiateMVars p.raw
  for ⟨m,bi⟩ in c.params do
    if !(← m.isAssigned) then
      if bi.isInstImplicit ||
          (fixed || !(r.find? (· == mkMVar m)).isSome) && !(← isProp (← m.getType)) then
        throwError "couldn't infer argument {mkMVar m} : {← m.getType}"
  return c

def candidate (g : Goal) (fixed : Bool) (e : Expr) : MetaM Candidate := do
  let (xs,bis,t) ← forallMetaTelescope (← inferType e)
  let proof := mkAppN e xs
  let ps := params xs bis
  match ← spec? t with
  | some (.reads p) => Candidate.finish ⟨proof,p,ps,none⟩ g fixed
  | some (.model m r) =>
    -- Lifts-only rules synthesise models; don't try those against a fixed raw
    if r.isNone && fixed then throwError "opaque model"
    let tryOne eta := do (← prepareModel m r proof ps eta fixed).finish g fixed
    try commitIfNoEx (tryOne false)
    catch _ => tryOne true
  | none => throwError "not a rule"

/-! ### Synthesizing a model

To fill the raw model `?m` when proving `LiftsOn f U`, we just pose a reading
problem with generic `x ∈ U` and generic `y` reading it, requesting

    Reads (f x) (fun [i] => ?m y)

and then abstract the synthesized raw value. For instance, if we found a
raw `r` witnessing

    Reads (f x) r

we try assigning

    ?m := fun [i] z => r[i / implicit index][(fun [_] => z) / y].

This is rechecked by definitional equality. The heuristic succeeds if `r` only
depends on `y` pointwise and didn't mention `x` or hypotheses about it.

We also synthesize under binders when a premise of a rule matches this shape.

* We track which variables are safe to *directly mention* in raw expressions
  (e.g., fixed summation indices vs moving inputs). Any semantic sub-term
  depending only on such variables is cheap: it can be represented by `rep`.
* Prefer styles that make dependencies visible. For instance, if
  constructing a raw sum, a proof of membership in a finset is available
  for proofs but shouldn't get into the term computed for the summand.
-/

/-- When synthesizing for goal `g`, `g.raw` applied to a fresh index
has the form `?m args`. A new binder explicitly among these arguments
is fixed; one like `y` in argument `y i` isn't. -/
def fixedArgs? (g : Goal) : MetaM (Option (Array FVarId)) := do
  unless g.raw.hasExprMVar do return none
  withLocalDeclD `i (mkConst ``UIdx) fun i => do
    let req ← head (mkApp g.raw i)
    unless req.getAppFn.isMVar do return none
    let args ← req.getAppArgs.mapM head
    return some <| args.filterMap (·.fvarId?)

/-- Special abstraction, only needed for non-patterns. -/
def abstractRaw (m : MVarId) (args : Array Expr) (val : Expr) : MetaM Unit := do
  let { lctx, type, .. } ← m.getDecl
  let type ← instantiateMVars type
  let val ← Core.betaReduce (← instantiateMVars val)
  let checkScope (xs : Array Expr) (e : Expr) : MetaM Unit := do
    if e.hasAnyFVar (fun i => !lctx.contains i && !xs.contains (mkFVar i)) then
      throwError "bad dependencies in model:{indentExpr e}"
    if e.hasExprMVar then
      for mv in (e.collectMVars {}).result do
        unless (← mv.getDecl).lctx.isSubPrefixOf lctx do
          throwError "bad metavariable dependencies in model:{indentExpr e}"
  checkScope #[] type
  let fn ← forallBoundedTelescope type (some args.size) fun ys _ => do
    unless ys.size == args.size do throwError "cannot expand model binders"
    let mut xs := #[]
    let mut zs := #[]
    for arg in args, y in ys do
      let (x,z) := if let .app f _ := arg then
          (f, mkLambda `i .instImplicit (mkConst ``UIdx) y)
        else (arg,y)
      unless x.isFVar && !xs.contains x && !lctx.contains x.fvarId! do
        throwError "not a model input variable: {x}"
      let decl ← x.fvarId!.getDecl
      if decl.isLet then throwError "unexpected let variable"
      let ty ← instantiateMVars decl.type
      checkScope xs ty
      unify (ty.replaceFVars xs zs) (← inferType z)
      xs := xs.push x
      zs := zs.push z
    checkScope xs val
    mkLambdaFVars ys (← Core.betaReduce (val.replaceFVars xs zs)) (etaReduce := true)
  unify (mkMVar m) fn

def assignRaw (req val : Expr) : MetaM Unit :=
  withLocalDeclD `i (mkConst ``UIdx) fun i => do
    let lhs ← head (mkApp req i)
    let rhs := mkApp val i
    if let .mvar m := lhs.getAppFn then
      let args ← lhs.getAppArgs.mapM head
      unless args.all (·.isFVar) do
        abstractRaw m args rhs
    unify lhs rhs

/-! ### Search -/

inductive Source
  | expr (e : Expr)
  | decl (n : Name)
  deriving Inhabited

abbrev Rules := Std.HashMap Key (List Expr)

/-- Ordering group for variables. Variables in an optional group (input
or raw input binders) needn't be exposed in side goals that don't use them. -/
structure Group where
  xs : Array Expr
  required : Bool
  deriving Inhabited

structure Ctx where
  rules : Rules := {}
  table : Table
  lctx : LocalContext
  insts : LocalInstances
  extra : Array Group := #[]
  forbidden : Array FVarId := #[]
  path : List Goal := []
  keeping : Bool := false

def Ctx.withGroups (c : Ctx) (gs : Array Group) : MetaM Ctx := do
  let mut rules := c.rules
  for g in gs do
    for x in g.xs do
      if let some k ← ruleKey? (← inferType x) then
        rules := rules.alter k (fun l => some (x :: l.getD []))
  return { c with rules := rules, extra := c.extra ++ gs }

/-- On entering a synthesis goal, mark new binders as forbidden unless explicit
model parameters. -/
def Ctx.flag (c : Ctx) (gs : Array Group) (allowed : Array FVarId) : Ctx := Id.run do
  let mut f := c.forbidden

  for g in gs do for x in g.xs do
    if !allowed.contains x.fvarId! then
      f := f.push x.fvarId!
  return { c with forbidden := f }

def Ctx.checkMVars (c : Ctx) (e : Expr) : MetaM Unit := do
  if e.hasExprMVar then
    for m in (e.collectMVars {}).result do
      unless (← m.getDecl).lctx.isSubPrefixOf c.lctx do
        throwError "unresolved metavariable with bad scope: {mkMVar m}"

structure CacheKey where
  goal : Goal -- fake raw if in synthesis mode
  fixed : Bool
  context : Option Expr
  forbidden : Array FVarId
  deriving BEq, Hashable

structure Solution where
  proof : Expr
  raw : Expr
  deriving Inhabited

structure State where
  goals : Array MVarId := #[]
  cache : Std.HashMap CacheKey Solution := {}

abbrev M := StateRefT State MetaM

/-- Emit a side goal (or a stuck reading with fixed raw argument). Quantify
over binders, dropping unused model inputs. -/
def emit (c : Ctx) (type : Expr) : M Expr := do
  let mut t ← Core.betaReduce (← instantiateMVars type)
  c.checkMVars t
  let mut args := #[]
  for g in c.extra.reverse do
    if c.keeping || g.required || t.hasAnyFVar (fun i => g.xs.contains (mkFVar i)) then
      for x in g.xs do c.checkMVars (← instantiateMVars (← inferType x))
      args := g.xs ++ args
      t ← instantiateMVars (← mkForallFVars g.xs t)
  c.checkMVars t
  if t.hasAnyFVar (fun i => !c.lctx.contains i) then
    throwError "bad side goal scope: {t}"
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead] "side goal: {t}"
  let hole ← mkFreshExprMVarAt c.lctx c.insts t .syntheticOpaque
  modify fun s => { s with goals := s.goals.push hole.mvarId! }
  return mkAppN hole args

def tryList (g : Goal) (fixed : Bool) (l : List Source) : MetaM (Option Candidate) := do
  for src in l do
    let e ← match src with
    | .expr e => pure e
    | .decl n => mkConstWithFreshMVarLevels n
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.match] "trying {e}"
    try
      let cand ← commitIfNoEx (candidate g fixed e)
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead] "using {e}"
      return some cand
    catch ex => trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.match] "no match for {e}: {ex.toMessageData}"
  return none

def Ctx.entries (c : Ctx) (k : Key) : List Source :=
  (c.rules.getD k []).map .expr ++
    (c.table.getD k []).map fun e => .decl e.decl

def Ctx.shorter (c : Ctx) (k : Key) : Bool := Id.run do
  for i in [:k.arity] do
    let j := { k with arity := k.arity - 1 - i }
    if c.rules.contains j || c.table.contains j then return true
  return false

def Ctx.safe (c : Ctx) (e : Expr) : Bool :=
  !(e.hasAnyFVar (c.forbidden.contains ·))

def unfold? (e : Expr) : MetaM (Option Expr) := do
  if let .fvar i := e.getAppFn then
    return (← i.getValue?).map (fun v => mkAppN v e.getAppArgs)
  withReducible (unfoldDefinition? e)

def isMatrix (ty : Expr) : MetaM Bool := do
  return (← withReducible (whnf ty)).isAppOfArity ``Matrix 3

/-- Backtracking only until a rule matches, not through proving premises.
Prefix lookup gives support for using array expressions as functions. -/
partial def pick? (c : Ctx) (g : Goal) (fixed extra : Bool) : MetaM (Option Candidate) :=
  withIncRecDepth do
  let e ← head g.sem
  let g := { g with sem := e }
  -- fast path for constants
  if !fixed && c.safe e then
    return some ⟨
      mkApp4 (mkConst ``Reads.rep) g.A g.R g.inst e,
      { g with raw := mkApp4 (mkConst ``rep) g.A g.R g.inst e },
      #[], none⟩
  let mut shorter := false
  if let some k := key? e then
    if let some cand ← tryList g fixed (c.entries k) then return some cand
    shorter := c.shorter k
  if e.isLambda then
    let n := if ← isMatrix g.A then ``matrix_intro else ``pi_intro
    return ← tryList g fixed [.decl n]
  let index (f : Expr) := do
    return Source.decl (if ← isMatrix (← inferType f) then ``matrix_index else ``Reads.index)
  if shorter || extra then
    if let .app f a := e then
      if fixed || c.safe a then
        let n := if ← isMatrix (← inferType f) then ``matrix_row else ``Reads.apply
        if let some cand ← tryList g fixed [.decl n] then return some cand
      if let some cand ← tryList g fixed [← index f] then return some cand

  if let some e' ← unfold? e then
    if let some cand ← pick? c { g with sem := e' } fixed extra then return some cand
  let A ← withReducible (whnf g.A)
  if fixed then
    if A.isAppOf ``Fin then
      if let some cand ← tryList g fixed [.decl ``Reads.fin] then return some cand
    if A.isConstOf ``Bool then
      if let some cand ← tryList g fixed [.decl ``Reads.bool] then return some cand
    -- Unit is PUnit
    if A.isAppOf ``PUnit then
      if let some cand ← tryList g fixed [.decl ``Reads.unit] then return some cand
  else if !shorter then
    -- index into an arbitrary constant table
    if let .app f a := e then
      if c.safe f && (← withReducible <| whnf (← inferType a)).isAppOf ``Fin then
        return ← tryList g fixed [← index f]
  return none

partial def headRep (e : Expr) : MetaM Bool := withIncRecDepth do
  let e ← head e
  if e.isAppOf ``rep then return true
  if let some e ← unfold? e then headRep e else return false

def choose? (c : Ctx) (g : Goal) (fixed : Bool) : MetaM (Option Candidate) := do
  if fixed then
    let repHead ← withLocalDeclD `i (mkConst ``UIdx) fun i => headRep (mkApp g.raw i)
    if repHead then
      if let some cand ← tryList g fixed [.decl ``Reads.rep] then return some cand
      return ← pick? c g fixed true
  pick? c g fixed false

def side (c : Ctx) (type : Expr) : M Expr := do
  let type ← Core.betaReduce (← instantiateMVars type)
  for g in c.extra.reverse do
    for x in g.xs.reverse do
      if (← Core.betaReduce (← instantiateMVars (← inferType x))) == type then return x
  if type.isAppOfArity ``Membership.mem 5 && (type.getArg! 3).isAppOf ``Set.univ then
    if ← withDefault (isDefEq type (mkConst ``True)) then return mkConst ``True.intro
  emit c type

def readable (t : Expr) : MetaM Bool :=
  forallTelescope t fun _ body => return (← spec? body).isSome

/-- Key includes the most recent binder. A fresh binder extension uses fresh
variables, so hits occur with the same binder context. -/
def Ctx.cacheKey (c : Ctx) (g : Goal) (fixed : Bool) : CacheKey :=
  let g := if fixed then g else { g with raw := (.sort .zero) }
  ⟨g, fixed, (c.extra.back?).bind (·.xs.back?), c.forbidden⟩

mutual
partial def prove (c : Ctx) (type : Expr) : M Expr :=
  forallTelescope type fun xs t => do
    let gs := if xs.isEmpty then #[] else #[Group.mk xs true]
    let body ← match ← spec? t with
    | some (.reads g) => solve c gs g
    | some (.model m r?) =>
      let r ← match r? with
      | some r => pure r
      | none =>
        let ty := mkApp (mkConst ``Hy [1]) (← mkArrow m.R m.S)
        mkFreshExprMVar ty
      let mt ← withDefault <| unfoldDefinition (m.type r)

      let pr ← forallTelescope mt fun ys v => do
        let some (.reads g) ← spec? v | throwError "expected model expansion"
        let (c,gs) ←
          if r?.isNone then pure (← c.withGroups gs, #[])
          else pure (c,gs)
        let gs := gs ++ #[⟨ys.extract 0 2, false⟩, ⟨ys.extract 2 4, false⟩]
        mkLambdaFVars ys (← solve c gs g)
      if r?.isNone then instantiateMVars (m.lift r pr)
      else pure pr
    | none => throwError "zread expected Reads, ModelsOn or LiftsOn, got{indentExpr t}"
    mkLambdaFVars xs body

partial def solve (c : Ctx) (gs : Array Group) (g : Goal) : M Expr :=
    withIncRecDepth <| withTraceNode `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead (fun _ => return m!"goal {g.toExpr}") do
  let g := { g with sem := ← head g.sem }
  if g.sem.hasExprMVar then
    throwError "zread: metavariables in semantic expression{indentExpr g.sem}"
  let args? ← fixedArgs? g
  let fixed := args?.isNone
  let c ← c.withGroups gs
  let c := c.flag gs (args?.getD #[])
  let key := c.cacheKey g fixed
  let sol ←
    if let some s := (← get).cache[key]? then
      pure s
    else
      if c.path.any (fun h => h.sem == g.sem && (!fixed || h.raw == g.raw)) then
        throwError "zread: rule loop at{indentExpr g.toExpr}"
      let s ← match ← choose? c g fixed with
      | some cand => build {c with path := g :: c.path} cand
      | none =>
        unless fixed && !c.path.isEmpty do
          throwError "zread: no matching rule for{indentExpr g.toExpr}"
        pure ⟨← emit c g.toExpr, g.raw⟩

      modify fun st => { st with cache := st.cache.insert key s }
      pure s
  unless fixed do assignRaw g.raw sol.raw
  return sol.proof

partial def build (c : Ctx) (cand : Candidate) : M Solution := do
  -- recurse first: side premises may depend on synthesized raw expressions
  for p in cand.params do
    unless ← p.id.isAssigned do
      let t ← instantiateMVars (← p.id.getType)
      if ← readable t then
        let e ← prove c t
        if ← p.id.isAssigned then throwError "unexpected assignment"
        unless ← p.id.checkedAssign e do throwError "couldn't assign premise"
  for p in cand.params do
    unless ← p.id.isAssigned do
      let t ← instantiateMVars (← p.id.getType)
      unless ← isProp t do throwError "zread couldn't synthesize: {t}"
      let e ← side c t
      if ← p.id.isAssigned then throwError "unexpected assignment"
      unless ← p.id.checkedAssign e do throwError "couldn't assign premise"
  return ⟨← instantiateMVars cand.proof, ← instantiateMVars cand.pat.raw⟩
end

def solveGoal (type : Expr) (hints : Array Expr) (keeping := false) :
    MetaM (Expr × List MVarId) := withTransparency .implicit do
  let type ← instantiateMVars type
  ground type
  let mut rules := {}
  for e in hints.reverse do
    let e ← instantiateMVars e
    ground e
    let t ← instantiateMVars (← inferType e)
    ground t
    let k ← ruleKey t
    rules := (rules : Rules).alter k (fun l => some (e :: l.getD []))
  let c : Ctx := { rules, keeping, table := ext.getState (← getEnv), lctx := ← getLCtx,
                   insts := ← getLocalInstances }
  let (e, st) ← (prove c type).run {}
  let e ← instantiateMVars e
  for mv in ← getMVarsNoDelayed e do
    unless st.goals.contains mv do
      throwError "zread: unresolved metavariable: {mkMVar mv}"
  return (e, st.goals.toList)

/-- Construct readings or models using reading rules. Explicit local facts/rules
go in `zread [h, ...]`. Remaining goals for e.g. the hypotheses of rules. To
keep even unused binders, use `zread (keeping) [h, ...]`. -/
scoped syntax "zread" (" (" &"keeping" ")")? (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| zread $[(keeping%$k)]? $[[$hs,*]]?) => withMainContext do
  let hints ← if let some hs := hs then
      hs.getElems.mapM fun h => elabTerm h none
    else pure #[]
  let g ← getMainGoal
  let (e,gs) ← solveGoal (← g.getType) hints k.isSome
  unless ← g.checkedAssign e do throwError "zread: couldn't assign proof"
  replaceMainGoal gs

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead
