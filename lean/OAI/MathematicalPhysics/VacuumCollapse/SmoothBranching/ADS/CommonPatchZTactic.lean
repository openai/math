module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonPatchZBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Automation for patch regularity

Implementation of the `zpatch` tactic. See `PatchZ.API` for usage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

open ZoomCalc

public section

namespace PatchZ

variable [Zoom] {A B C R S T : Type}
  [Reps A R] [Arcs A] [KClose A]
  [Reps B S] [Arcs B]
  [Reps C T] [Arcs C]

variable {s : Set A}

theorem comp [GenericTheory] [KModel A] [KClose B] [KModel B]
    {f : A → B} {g : B → C} {t : Set B}
    (hg : PatchZ g t) (hf : PatchZ f s) (hm : Set.MapsTo f s t) :
    PatchZ (fun x => g (f x)) s := by
  intro u c h
  have sf := hf c h
  apply SmoothZ.comp (hg (c.image sf.liftsOn) ?_) sf c (Set.mapsTo_image _ _)
  exact (hm.mono_left h).image_subset

theorem apply {ι : Type} {f : A → ι → B} (h : PatchZ f s) (i : ι) :
    PatchZ (fun x => f x i) s :=
  fun _ c ht => (h c ht).apply i

theorem row {ι κ : Type} {f : A → Matrix ι κ B} (h : PatchZ f s) (i : ι) :
    PatchZ (fun x => f x i) s :=
  apply (f := fun x i j => f x i j) h i

theorem pi {ι : Type} [Finite ι] {f : A → ι → B}
    (h : ∀ i, PatchZ (fun x => f x i) s) : PatchZ f s :=
  fun _ c ht => .pi (fun i => h i c ht)

theorem matrixRows {ι κ : Type} [Finite ι] {f : A → Matrix ι κ B}
    (h : ∀ i, PatchZ (fun x => f x i) s) : PatchZ f s :=
  pi (f := fun x i j => f x i j) h

/-- Graph over the domain. Used in rules for operators on fields, e.g.,
to ensure regularity through the points on the graph when evaluating
the operator at `f x`. -/
@[expose] def over {X Y : Type} (s : Set X) (f : X → Y) : Set (X × Y) :=
  (fun x => (x,f x)) '' s

omit [Zoom] in
theorem all_over {X Y : Type} (s : Set X) (f : X → Y) (P : X × Y → Prop)
    (h : ∀ x ∈ s, P (x, f x)) : ∀ z ∈ over s f, P z := by
  rintro _ ⟨_,hx,rfl⟩
  exact h _ hx

end PatchZ

end
namespace ZPatch

open Lean Meta Elab Tactic

public section
meta section

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZPatch

/-! Search rules are indexed by head and arity **after applying to a variable**.
Two kinds: direct and auto-precompose. Keep the premise search deterministic:
once we match a rule, commit to it.

The matching approach here is similar to that of the reading tactic.
-/

inductive Head where
  | const (name : Name)
  | var (id : FVarId)
  deriving Inhabited, BEq, Hashable

structure Key where
  head : Head
  arity : Nat
  deriving Inhabited, BEq, Hashable

def key? (e : Expr) : Option Key := do
  let h ← match e.getAppFn with
    | .const n .. => some (Head.const n)
    | .fvar i => some (.var i)
    | _ => none
  return ⟨h, e.getAppNumArgs⟩

/-- A few combinators gauge-fixed throughout matching and side goals.
Don't unfold arbitrary operations. -/
def combinator (e : Expr) : Bool :=
  [``id, ``Function.comp, ``Function.uncurry, ``Function.curry].contains (e.getAppFn.constName?.getD .anonymous)

/-- Clean simple projections too. -/
partial def wh (e : Expr) : MetaM Expr := withIncRecDepth do
  let e ← withConfig (fun c => { c with zetaDelta := false }) (whnfCore e)
  let e ← if let .proj ``Prod i x := e.getAppFn then
      let pr ← withDefault <| mkAppM (if i == 0 then ``Prod.fst else ``Prod.snd) #[x]
      pure (mkAppN pr e.getAppArgs)
    else pure e
  if combinator e then return ← wh (← withDefault <| unfoldDefinition e)
  if e.getAppNumArgs ≥ 3 && (e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd) then
    let args := e.getAppArgs
    let x ← wh args[2]!
    if x.isAppOfArity ``Prod.mk 4 then
      let i := if e.isAppOf ``Prod.fst then 2 else 3
      return ← wh (mkAppRange (x.getArg! i) 3 args.size args)
  return e

structure Goal where
  zoom : Expr
  A : Expr
  R : Expr
  B : Expr
  S : Expr
  repA : Expr
  arcA : Expr
  closeA : Expr
  repB : Expr
  arcB : Expr
  fn : Expr
  dom : Expr
  deriving Inhabited

def Goal.type (g : Goal) : Expr :=
  mkAppN (mkConst ``PatchZ) #[g.zoom, g.A, g.R, g.B, g.S, g.repA, g.arcA, g.closeA, g.repB,
    g.arcB, g.fn, g.dom]

def asGoal? (e : Expr) : MetaM (Option Goal) := do
  match_expr ← wh e with
  | PatchZ z A R B S r a c t b f s => return some ⟨z,A,R,B,S,r,a,c,t,b,f,s⟩
  | _ => return none

def asGoal (e : Expr) : MetaM Goal := do
  let some g ← asGoal? e | throwError "expected a PatchZ goal, got{indentExpr e}"
  return g

def ruleKey (type : Expr) : MetaM Key := do
  let lctx ← getLCtx
  forallTelescope type fun _ e => do
    let g ← asGoal e
    withLocalDeclD `x g.A fun x => do
      let b ← wh (mkApp g.fn x)
      let some k := key? b | throwError "unexpected head in zpatch rule:{indentExpr b}"
      if let .var id := k.head then
        unless lctx.contains id do throwError "expected a fixed head symbol:{indentExpr b}"
      return k

structure Rule where
  decl : Name
  pre : Bool
  priority : Nat
  deriving Inhabited

abbrev Table := Std.HashMap Key (List Rule)

initialize db : SimpleScopedEnvExtension (Key × Rule) Table ← registerSimpleScopedEnvExtension {
  initial := {}
  addEntry := fun t (k,r) => t.alter k fun l =>
    some ((r :: l.getD []).mergeSort fun a b => a.priority ≥ b.priority)
}

/-- Direct combinator for `zpatch`. -/
scoped syntax (name := zpatchAttr) "zpatch" (ppSpace prio)? : attr
attribute [macro zpatchAttr] Attributes.qualified
/-- Combinator for `zpatch`, also usable by precomposition. -/
scoped syntax (name := zpatchPreAttr) "zpatch_pre" (ppSpace prio)? : attr
attribute [macro zpatchPreAttr] Attributes.qualified

initialize do
  for (name,pre) in [(``zpatchAttr,false),(``zpatchPreAttr,true)] do
    Attributes.register {
      name, descr := "zpatch rule"
      add := fun decl stx kind => do
        let priority ← getAttrParamOptPrio stx[1]
        let key ← MetaM.run' do ruleKey (← getConstInfo decl).type
        db.add (key, ⟨decl,pre,priority⟩) kind
    }

def unify (e f : Expr) : MetaM Unit := do
  unless ← isDefEq e f do throwError "couldn't unify{indentExpr e}\nwith{indentExpr f}"

/--
Match an application (or more general pattern) structurally before asking
unification. In particular ignore instance arguments in this pass, so that
an addition pattern matches plus written with definitionally equal additive
structure before typeclasses are synthesized.
-/
partial def firstPass (p b : Expr) : MetaM Unit := withIncRecDepth do
  unless p.hasMVar do return
  let p ← wh p
  let b ← wh b
  if let .lam _ d e _ := p then
    if let .lam _ d' e' _ := b then
      if ← isDefEq d d' then
        withLocalDeclD `x d' fun x => firstPass (e.instantiate1 x) (e'.instantiate1 x)
        return
  if p.isApp && (key? p).isSome && key? p == key? b then
    let mut ty ← inferType b.getAppFn
    for a in p.getAppArgs, c in b.getAppArgs do
      if let .forallE _ _ t bi := ty then
        unless bi.isInstImplicit do firstPass a c
        ty := t
      else firstPass a c
    return
  if let .app f a := p then
    -- Include patterns for indexing arrays: ?f x ?i.
    if f.getAppFn.isMVar && !a.isFVar then
      if let .app g c := b then
        firstPass f g
        firstPass a c
        return
  discard <| isDefEq p b

def ground (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "unresolved metavariable:{indentExpr e}"
  return e

def ofProj? (i : Nat) (e : Expr) : Option Expr :=
  if e.isAppOfArity (if i == 0 then ``Prod.fst else ``Prod.snd) 3 then some (e.getArg! 2)
  else if let .proj ``Prod j x := e then if i == j then some x else none
  else none

/-- β-reduced argument, product projections also normalized.
Only cleanup (not required for matching). -/
def tidy (e : Expr) : CoreM Expr := do
  Core.transform e (post := fun x => do
    if x.isHeadBetaTarget then return .visit x.headBeta
    if x.isAppOfArity ``Prod.mk 4 then
      if let some a := ofProj? 0 (x.getArg! 2) then
        if ofProj? 1 (x.getArg! 3) == some a then return .done a
    if (x.isAppOf ``Prod.fst || x.isAppOf ``Prod.snd) && x.getAppNumArgs ≥ 3 then
      let q := x.getArg! 2
      if q.isAppOfArity ``Prod.mk 4 then
        let p := if x.isAppOf ``Prod.fst then 2 else 3
        return .visit (mkAppRange (q.getArg! p) 3 x.getAppNumArgs x.getAppArgs)
    return .done x)

/-- Try recovering multiple components of a precomposition argument from
the pattern by expanding the metavariable for that argument as a tuple. -/
def tuple (X A : Expr) (depth : Nat) : MetaM Expr := do
  let leaf := do mkFreshExprMVar (← mkArrow X A)
  match depth with
  | 0 => leaf
  | d + 1 =>
    match_expr ← withReducible (whnf A) with
    | Prod P Q =>
      let a ← tuple X P d
      let b ← tuple X Q d
      let body := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) P Q
        (mkApp a (mkBVar 0)) (mkApp b (mkBVar 0))
      return mkLambda `x .default X body
    | _ => leaf

structure Application where
  proof : Expr
  premises : Array MVarId
  deriving Inhabited

/-- Discharge instance binders when possible. -/
def instances (xs : Array Expr) (bis : Array BinderInfo) : MetaM Unit := do
  for _ in [:xs.size] do
    let mut more := false
    let mut improved := false
    for x in xs, bi in bis do
      if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
        let t ← instantiateMVars (← inferType x)
        if let .some v ← trySynthInstance t then
          unify x v
          improved := true
        else more := true
    unless more && improved do break

inductive Mode where
  | direct | pre | tuple

def matchesGoal (t : Expr) (g : Goal) : MetaM Unit := do
  let r ← asGoal t
  let fn ← withLocalDeclD `x r.A fun x => do
    mkLambdaFVars #[x] (← wh (mkApp r.fn x))
  unify {r with fn}.type g.type

def applyRule (mode : Mode) (rule : Expr) (g : Goal) : MetaM Application := do
  let (xs,bis,t) ← forallMetaTelescope (← inferType rule)
  let r ← asGoal t
  unify r.zoom g.zoom
  unify r.B g.B
  unify r.S g.S
  let arg? ← match mode with
    | .pre => pure <| some (← mkFreshExprMVar (← mkArrow g.A r.A))
    | .tuple => pure <| some (← tuple g.A r.A 6)
    | .direct =>
      unify r.A g.A
      unify r.R g.R
      firstPass r.dom g.dom
      pure none
  withLocalDeclD `x g.A fun x => do
    let y := arg?.elim x (mkApp · x)
    firstPass (mkApp r.fn y) (mkApp g.fn x)
  instances xs bis

  let mut p := mkAppN rule xs
  if let some arg := arg? then
    let arg ← tidy (← ground arg)
    let hGoal := { g with B := r.A, S := r.R, repB := r.repA, arcB := r.arcA, fn := arg }
    let h ← mkFreshExprMVar (← ground hGoal.type)
    let maps ← mkFreshExprMVar (← ground (← mkAppM ``Set.MapsTo #[arg, g.dom, r.dom]))
    p ← mkAppM ``PatchZ.comp #[p,h,maps]
    matchesGoal (← inferType p) g
  else
    matchesGoal t g
  for x in xs, bi in bis do
    if bi.isInstImplicit then discard <| ground x
  -- want outstanding premise metavariables and no other mvars
  p ← instantiateMVars p
  let pending := (p.collectMVars {}).result
  for m in pending do
    let decl ← m.getDecl
    let here ← getLCtx
    unless here.isSubPrefixOf decl.lctx && decl.lctx.isSubPrefixOf here do
      throwError "unexpected subgoal scope"
    let t ← ground decl.type
    unless ← isProp t do throwError "non-proof argument not inferred:{indentExpr t}"
  return ⟨p,pending⟩

structure Ctx where
  table : Table
  hints : Std.HashMap Key (List Expr)
  unfold : Array FVarId
  defs : Array Name
  lctx : LocalContext
  instances : LocalInstances

def attempt (g : Goal) (rule : Expr) (pre : Bool) : MetaM (Option Application) := do
  for mode in Mode.direct :: (if pre then [Mode.pre, .tuple] else []) do
    try
      let app ← commitIfNoEx (applyRule mode rule g)
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZPatch] "using {rule}"
      return some app
    catch ex => trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZPatch] "miss {rule}: {ex.toMessageData}"
  return none

def expand? (c : Ctx) (b : Expr) : MetaM (Option Expr) := do
  match b.getAppFn with
  | .const n .. => if c.defs.contains n then withDefault <| unfoldDefinition? b else pure none
  | .fvar i =>
    unless c.unfold.contains i do return none
    return (← i.getValue?).map fun v => mkAppN v b.getAppArgs
  | _ => return none

def isMatrix (t : Expr) : MetaM Bool := do
  return (← withReducible (whnf t)).isAppOf ``Matrix

/-- Builtin decomposition hints. -/
structure Info where
  key : Option Key
  atom : Option Name
  fallback : Option Name

def inspect (g : Goal) : MetaM (Goal × Info) :=
  withLocalDeclD `x g.A fun x => do
    let b ← wh (mkApp g.fn x)
    let g := { g with fn := ← mkLambdaFVars #[x] b }
    if b == x then return (g,⟨none,some ``PatchZ.id,none⟩)
    unless b.containsFVar x.fvarId! do return (g,⟨none,some ``PatchZ.const,none⟩)
    if b.isLambda then
      let n := if ← isMatrix g.B then ``PatchZ.matrixRows else ``PatchZ.pi
      return (g,⟨none,some n,none⟩)
    let mut fallback := none
    if let .app f a := b then
      unless a.containsFVar x.fvarId! do
        fallback := some (if ← isMatrix (← inferType f) then ``PatchZ.row else ``PatchZ.apply)
    return (g,⟨key? b, none, fallback⟩)

def Goal.expand? (g : Goal) (c : Ctx) : MetaM (Option Goal) :=
  withLocalDeclD `x g.A fun x => do
    let some b ← ZPatch.expand? c (← wh (mkApp g.fn x)) | return none
    return some { g with fn := ← mkLambdaFVars #[x] (← Core.betaReduce b) }

partial def choose (c : Ctx) (g : Goal) : MetaM Application := withIncRecDepth do
  let (g, info) ← inspect g
  if let some n := info.atom then
    return ← applyRule .direct (← mkConstWithFreshMVarLevels n) g
  if let some k := info.key then
    -- explicit hints, then registered rules
    for h in c.hints.getD k [] do
      if let some a ← attempt g h true then return a
    for r in c.table.getD k [] do
      if let some a ← attempt g (← mkConstWithFreshMVarLevels r.decl) r.pre then return a
  if let some g' ← g.expand? c then return ← choose c g'
  -- Array access
  if let some n := info.fallback then
    if let some a ← attempt g (← mkConstWithFreshMVarLevels n) false then return a
  throwError "zpatch no rule for{indentExpr g.type}"

/-- Compress the domain in a pointwise side condition. -/
def compress? (t : Expr) : MetaM (Option Application) := do
  let .forallE n ty (.forallE _ m body _) _ := t | return none
  if body.hasLooseBVar 0 then return none
  match_expr m with
  | Membership.mem _ _ _ s' x =>
    if x != mkBVar 0 || s'.hasLooseBVars then return none
    match_expr ← wh s' with
    | PatchZ.over _ _ s f =>
      let P := mkLambda n .default ty (body.lowerLooseBVars 1 1)
      let e ← mkAppM ``PatchZ.all_over #[s, f, P]
      let m ← mkFreshExprMVar (← inferType e).bindingDomain!
      let proof := mkApp e m
      unify (← inferType proof) t
      return some ⟨proof, #[m.mvarId!]⟩
    | _ => return none
  | _ => return none

def trivialSide? (t : Expr) : MetaM (Option Expr) := do
  match_expr t with
  | Membership.mem _ _ _ s _ =>
    if s.isAppOf ``Set.univ then
      if ← withDefault (isDefEq t (mkConst ``True)) then
        return some (mkConst ``True.intro)
    return none
  | _ => return none

structure State where
  -- Closed goal type ↦ closed proof. `none` while busy.
  cache : Std.HashMap Expr (Option Expr) := {}
  goals : Array MVarId := #[]

abbrev M := StateRefT State MetaM

def memo (xs : Array Expr) (t : Expr) (k : Expr → M Expr) : M Expr := do
  let key ← mkForallFVars xs t
  match (← get).cache[key]? with
  | some (some proof) => return mkAppN proof xs
  | some none => throwError "zpatch rule loop at{indentExpr t}"
  | none =>
    modify fun s => { s with cache := s.cache.insert key none }
    let proof ← k key
    let closed ← mkLambdaFVars xs proof
    modify fun s => { s with cache := s.cache.insert key (some closed) }
    return proof

/-- Search. All side conditions become goals at the original context,
possibly quantified over binders introduced on the way. -/
partial def prove (c : Ctx) (xs : Array Expr) (t : Expr) : M Expr :=
  withIncRecDepth do
    let run (a : Application) : M Expr := do
      for m in a.premises do
        let e ← prove c xs (← instantiateMVars (← m.getType))
        if ← m.isAssigned then throwError "unexpected assignment"
        unless ← withDefault (m.checkedAssign e) do throwError "failed assigning premise"
      instantiateMVars a.proof
    let t ← wh t
    let t ← if t.isAppOf ``Set.MapsTo then withDefault (unfoldDefinition t) else pure t
    if let .forallE n ty body bi := t then
      if let some a ← compress? t then
        return ← memo xs t fun _ => run a
      return ← withLocalDecl n bi ty fun x => do
        mkLambdaFVars #[x] (← prove c (xs.push x) (body.instantiate1 x))
    if let some g ← asGoal? t then
      return ← memo xs t fun _ => withTraceNode `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZPatch (fun _ => return m!"goal {t}") do
        run (← choose c g)
    let t ← tidy t
    if let some e ← trivialSide? t then return e

    memo xs t fun key => do
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZPatch] "side goal: {key}"
      let m ← mkFreshExprMVarAt c.lctx c.instances key .syntheticOpaque
      modify fun s => { s with goals := s.goals.push m.mvarId! }
      return mkAppN m xs

def solve (g : MVarId) (hints : Array Expr) (defs : Array Ident) : MetaM (List MVarId) :=
  g.withContext <| withTransparency .implicit do
    let mut c : Ctx := {
      table := db.getState (← getEnv), lctx := ← getLCtx, instances := ← getLocalInstances
      hints := {}, unfold := #[], defs := #[]
    }
    for d in defs do
      match c.lctx.findFromUserName? d.getId with
      | some x =>
        unless x.isLet do throwError "not a definition: {d}"
        c := { c with unfold := c.unfold.push x.fvarId }
      | none =>
        let n ← realizeGlobalConstNoOverloadWithInfo d
        c := { c with defs := c.defs.push n }
    for h in hints.reverse do
      let h ← ground h
      let k ← ruleKey (← ground (← inferType h))
      c := { c with hints := c.hints.alter k (fun l => some (h :: l.getD [])) }
    let ty ← ground (← g.getType)
    let goal ← asGoal ty
    let ty := { goal with fn := ← Core.betaReduce goal.fn }.type
    let (e, s) ← (prove c #[] ty).run {}
    unless ← withDefault (g.checkedAssign e) do throwError "couldn't assign zpatch proof"
    return s.goals.toList

/-- Prove `PatchZ`, possibly leaving side conditions.
Hints are rules or specific facts concluding `PatchZ`.
-/
scoped syntax "zpatch" (" [" term,* "]")? (ppSpace &"unfolding " "[" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| zpatch $[[$hs,*]]? $[unfolding [$defs,*]]?) => withMainContext do
    let hints ← hs.getD {} |>.getElems.mapM (elabTerm · none)
    replaceMainGoal (← solve (← getMainGoal) hints (defs.getD {}).getElems)

end
end
end ZPatch

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
