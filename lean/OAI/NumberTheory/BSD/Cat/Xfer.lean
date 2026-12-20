module
public import OAI.NumberTheory.BSD.Cat.XferAttr
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.SynthInstance
public meta import Lean.Meta.ExprDefEq

/-!
# Transport tactic

Generic automation for the following pattern (examples: transport across
an additive functor or to a rank ultraproduct).

* Write `xfer` for goals
```
Relation args... x y
```
  where `x` is the source term (e.g. a morphism, or a family of morphisms)
  and `y` its proposed image. `Relation` must be a constant. The arguments
  packed into `args` may include type parameters, transport data, link
  data, even proofs.
* The tactic can often infer unknowns in `args` or `y`. `x` must be known.
  It recurses on `x` via rules, using its syntactic head.
* `Relation args... x y` may be a proposition or a type. Also leading
  `∀` binders are OK (tactic introduces them).
* Register rules via `@[xfer]` on declarations unifying this same pattern.
  Use a dedicated constant for the relation! Even if it's mathematically
  just equality, wrap it as its own relation, or the tactic may treat
  *every* equality premise of *any* rule as an xfer goal.
* It also uses local hypotheses or data in the form
  `Relation args... x y` or `∀ ..., Relation args... x y`.
* To recurse on premises `Relation args... x y` where there are *no*
  registered rules for that `Relation` (e.g. relying on local hypotheses),
  mark it with `attribute [xfer_relation] Relation`.
  At top-level no marking is needed.

There is term syntax `xfer% type` to produce a term of that type and infer
missing arguments in it (`_`). Type elaborated eagerly and without
feedback from the surrounding term's expected type; ensure enough
annotations.

## Getting started

Import this module, plus your math modules. No `meta import` needed to use
the tactic. For example, with `OAI.NumberTheory.BSD.Cat.LinkCut`:
```lean
open SF SF.Stage SF.Stage.Obj
variable {C D : Stage} {F : AddFun C D} {X Y : C.Obj} {x y : D.Obj}
variable (l : F.Link X x) (m : F.Link Y y)

example : (l.prod m).relHom l (X.id ∘ₒ X.fst Y) (x.id ∘ₒ x.fst y) := by xfer

include l m in
example [F.Exact] : F.Link (X.fst Y).ker.sub (x.fst y).ker.sub := by
  -- Need l and m in scope
  xfer

example {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} (hf : l.relHom m f f')
    {g : Y ⟶ₒ X} {g' : y ⟶ₒ x} (hg : m.relHom l g g')
    (h : g ∘ₒ f = 0) : g' ∘ₒ f' = 0 := by
  -- Infer the transformed arrows then transport the equation:
  exact (xfer% l.relHom l (g ∘ₒ f) _).congr_eq (xfer% l.relHom l 0 _) h
```

Debugging:
* `set_option trace.xfer true`, also
  `set_option trace.xfer.candidates true` for failed match attempts.
* Have link data explicitly in context for **all** primitive objects and
  constructions. (In a section, remember `include` if needed.) Even
  though a hypothesis relating two arrows might imply the existence of
  object links for their endpoints, don't expect the tactic to derive
  those.
* As with `simp` or typeclass inference, you want one obvious syntactic
  way of applying each rule, no ambiguity in link data or instances, and
  one normal form (including for implicit arguments!). When registering
  a rule with conclusion `Relation args... x y`, avoid relying on implicit
  unfolding of abbreviations; check the actual syntax of the rule. For
  the *goal*, similarly, use a canonical syntax. Don't expect magic
  unfolding. If relying on defeq, remember transparency is `.instances`.
* If a rule fails, break up the derivation; try a manual step; also ensure
  all needed imports.

## Designing rules

Try to view your relation conceptually as computing, from the syntax of x
(and maybe a few known arguments like a functor parameter F), the remaining
data (y, links, proof of compatibility, ...). **Design for synthesis**. A
rule should translate one construction in terms of translations of
components. Even if your end user only checks compatibility on a known
pair, recursive calls may need to synthesize, e.g., the intermediate link
in a composite. Rules are used by matching, then recursively solving
premises in telescope order. So a parameter like F should be known by
the time it's needed, and all output data should be deducible by the time
the last premise is handled.

Rules should have a head constant for `x`, syntactically (after stripping
leading lambdas). Use a dedicated constant when possible. If several rules
are available for the same head, they should be distinguishable by simple
matching (say, rules for smul of scalars of different types). No backtracking
after choosing a rule; in particular, **instance arguments of rules are not
synthesized to determine rule choice**. If needed, manage alternatives via
`[local xfer high]`.

For families `x` (e.g. sequence to transport to ultraproduct), use lambdas,
higher-order patterns in rules, pointwise notation even for 0 and +, e.g.
`(fun i => a i + b i)` not `(a + b)` (head symbol inside lambda matches, and
no unfolding of addition required).

Performance: make modular rules. Despite some caching, don't rely on tactic
or kernel being able to process huge expanded expression trees, especially
with nested binders. And avoid large defeq problems.

## More details of the algorithm (heuristic)

* Relations, rule conclusions and premises (also local assumptions) must
  literally have the application form indicated, after stripping leading
  forall binders (if any). It's best to use a constant even as a wrapper for
  logically trivial relations; e.g. `def Rel (f g : ...) : Prop := True`.
* For candidate rules, need same relation constant **and** same key of the
  source: head constant after stripping lambdas (anonymous if none).
  For local assumptions and goals we look through head-beta-redexes when
  determining this key; not when registering rules. No wildcards (so e.g.
  local assumption `∀ x, Relation x x` won't fire on sources with a head
  constant!). If no rule fits, may try unfolding the source one step (at
  instances transparency, or a let-bound variable) and repeating.
* We consider local assumptions first (most recent first; require no
  expression metavariables in their type); then registered rules by
  priority. For matching, we match the source first; then also require a
  match for each other argument that's known in the goal (no expression
  metavariables), but ignore arguments containing unknowns. If this fails
  for all rules, there is a fallback for partial matches that got stuck on
  some non-source arguments. Matching tries to prioritize syntactic
  congruence, especially at the outer layer of the source. But it also
  uses defeq and is not strictly syntax preserving. You should avoid
  relying on this to distinguish defeq sources. Generally, matching tries
  to handle higher-order patterns but does not guarantee success.
* Once a rule is selected, we process premises in telescope order,
  deferring those not ready yet. Instance binders of known type: try
  instance synthesis (if not already assigned). For a premise of form
  `Relation args... x y` possibly wrapped in forall: if `x` (and binder
  types) known and `Relation` marked by `@[xfer_relation]` or has
  registered rules: **commit** to solving recursively. If stuck (no
  premise ready), can also try local hypothesis for fully specified Prop
  side conditions.
* Finally matches the derived conclusion to the goal, filling unknowns;
  this too should be a (possibly higher-order) pattern match. As usual,
  check the result: e.g., proof placeholders might not all be filled in.
-/

meta section
open Lean Meta

public section
syntax (name := xfer_relation) &"xfer_relation" : attr
end

namespace OAI.NumberTheory.BSD.Xfer

initialize registerTraceClass `xfer
initialize registerTraceClass `xfer.candidates

public initialize rels : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    initial := ∅
    addEntry := fun s n => s.insert n
  }

initialize registerBuiltinAttribute {
  name := `xfer_relation
  descr := "mark relation as eligible for xfer recursion, even without xfer lemmas"
  add := fun n _ k => rels.add n k
}

/-- View of a relation application. -/
structure View where
  pre : Expr
  rel : Name
  src : Expr
  tgt : Expr
deriving Inhabited

def view? (type : Expr) : Option View := do
  let .app (.app p s) t := type.consumeMData | none
  return ⟨p, ← p.getAppFn.constName?, s, t⟩

/-- Head beta reduction. -/
partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := e.consumeMData
  let e' := e.headBeta
  if e' != e then head e'
  else return e

partial def key (e : Expr) : MetaM Name := withIncRecDepth do
  let e ← head e
  if e.isLambda then key e.bindingBody!
  else return sourceKey e

/-- Fallback: attempt one step of unfolding in the source. -/
partial def step? (e : Expr) : MetaM (Option Expr) := withIncRecDepth do
  let e ← head e
  if let .lam n t b bi := e then
    return ← withLocalDecl n bi t fun x => do
      let some b' ← step? (b.instantiate1 x) | return none
      let b' ← instantiateMVars b'
      if b'.hasExprMVar then return none
      return some (.lam n t (b'.abstract #[x]) bi)
  let f := e.getAppFn
  if let .fvar x := f then
    let some v := (← x.getDecl).value? | return none
    if (← read).trackZetaDelta then addZetaDeltaFVarId x
    return some (mkAppN v e.getAppArgs)
  if let .letE _ _ v b _ := f then
    return some (mkAppN (b.instantiate1 v) e.getAppArgs)
  unfoldDefinition? e

/-- Help match pattern p to ground term v, preferring syntactic congruence
even for projections. Also used (opportunistically) on non-patterns. No
guarantee; final unification is separate. Caller passes instantiated v
with no expression metavariables.

If `strict` try to enforce congruence in the *outermost* application,
so e.g. a rule for an object projection needn't also apply to another
definitionally equal object with a different bundle. -/
partial def pat (p v : Expr) (strict := false) : MetaM Bool := withIncRecDepth do
  let p ← head (← instantiateMVars p)
  let v ← head v
  if p == v then return true
  if !p.hasExprMVar && !strict then return ← isDefEq p v
  if p.getAppFn.isMVar then return ← isDefEq p v
  -- Composite proofs: don't impose congruence on proof derivations,
  -- but do try to infer abstracted metavars.
  if !strict then
    if ← isProof v then return ← isDefEq p v
  if p.isLambda || v.isLambda then
    let .forallE n t _ bi ← whnfForall (← inferType v) | return false
    let .forallE _ d .. ← whnfForall (← inferType p) | return false
    discard <| pat d t
    unless ← isDefEq d t do return false
    return ← withLocalDecl n bi t fun x => pat (mkApp p x) (mkApp v x) strict
  let f := p.getAppFn
  let g := v.getAppFn
  if p.isApp && (f == g || f.isConst && f.constName? == g.constName?) &&
      p.getAppNumArgs == v.getAppNumArgs then
    let mut ok := true
    for a in p.getAppArgs, b in v.getAppArgs do
      unless ← pat a b do ok := false
    if ok then
      if ← isDefEq f g then return true
    if strict then return false
  isDefEq (← instantiateMVars p) v

structure App where
  fn : Expr
  args : Array Expr
  bis : Array BinderInfo
  type : Expr

inductive Candidate where
  | hyp (h : FVarId)
  | rule (n : Name)

/-- Match source, then the closed arguments. Return whether full success (as
opposed to getting stuck on some closed arguments). -/
def attempt (g : View) (c : Candidate) : MetaM (Option (App × Bool)) := do
  let f ← match c with
    | .hyp h => pure (mkFVar h)
    | .rule n =>
      if !(← getEnv).contains n then return none
      mkConstWithFreshMVarLevels n
  withTraceNodeBefore `xfer.candidates (fun _ => return m!"try {f}") do
    let (args,bis,t) ← forallMetaTelescope (← instantiateMVars (← inferType f))
    let some v := view? t | return none
    if v.rel != g.rel || v.pre.getAppNumArgs != g.pre.getAppNumArgs then return none
    unless ← pat v.src g.src true <||> pat v.src g.src true do
      trace[xfer.candidates] "source mismatch: {v.src} vs {g.src}"
      return none
    let mut postponed := #[]
    for p in v.pre.getAppArgs.push v.tgt, a in g.pre.getAppArgs.push g.tgt do
      if a.hasExprMVar then continue
      unless ← pat p a do
        if !(← instantiateMVars p).hasExprMVar then
          -- Might have gotten closed during pat. Retry.
          unless ← pat p a do
            trace[xfer.candidates] "arg mismatch: {p} vs {a}"
            return none
        else
          postponed := postponed.push (p,a)
    unless ← isDefEq v.pre.getAppFn g.pre.getAppFn do return none
    let mut ok := true
    for (p,a) in postponed do
      unless ← pat p a do
        trace[xfer.candidates] "stuck or mismatch: {p} vs {a}"
        if !(← instantiateMVars p).hasExprMVar then return none
        ok := false
    return some (⟨f,args,bis,t⟩, ok)

def pickHere? (g : View) : MetaM (Option App) := do
  let k ← key g.src
  -- Rules for the exact key only, even the fallback anonymous key.
  let mut hs := []
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let t ← instantiateMVars h.type
    if t.hasExprMVar then continue
    let some v := view? t.getForallBody | continue
    if v.rel != g.rel then continue
    if (← key v.src) == k then
      hs := Candidate.hyp h.fvarId :: hs
  let rs := ((rules.getState (← getEnv)).getD g.rel ∅).getD k []
  let rs := rs.mergeSort fun a b => a.prio >= b.prio
  let save ← saveState
  let mut stuck := none
  for c in hs ++ rs.map (fun r => .rule r.decl) do
    if let some (a,ok) ← attempt g c then
      if ok then return some a
      if stuck.isNone then stuck := some c
    save.restore
  if let some c := stuck then
    return (← attempt g c).map Prod.fst
  return none

partial def pick? (g : View) : MetaM (Option App) := withIncRecDepth do
  if let some a ← pickHere? g then return some a
  if let some s ← step? g.src then
    let s ← instantiateMVars s
    if s != g.src && !s.hasExprMVar then
      trace[xfer.candidates] "retry with {s}"
      return ← pick? {g with src := s}
  return none

/-- Cache key. Context included as local hypotheses participate, and results
are valid just in that context. -/
structure Query where
  ctx : Array FVarId
  fn : Expr
  inputs : Array (Option Expr)
deriving BEq, Hashable

def query (type : Expr) : MetaM Query := do
  let ctx := (← getLCtx).getFVarIds
  let inputs := type.getAppArgs.map (fun e => if e.hasExprMVar then none else some e)
  return ⟨ctx,type.getAppFn,inputs⟩

abbrev M := StateT (Std.HashMap Query (Option (Expr × Expr))) MetaM

def ready (t : Expr) : MetaM Bool := do
  let some v := view? t.getForallBody | return false
  if v.src.hasExprMVar then return false
  let env ← getEnv
  return ((rels.getState env).contains v.rel || (rules.getState env).contains v.rel) &&
    domainsOk t
where
  domainsOk : Expr → Bool
  | .forallE _ d b _ => !d.hasExprMVar && domainsOk b
  | .mdata _ t => domainsOk t
  | _ => true

/-- Set `m` via unification. -/
def put (m val : Expr) : MetaM Unit := do
  unless ← isDefEq m val do throwError "xfer: failed setting {m} := {val}"
  if (← instantiateMVars m).hasExprMVar then
    throwError "xfer: could not instantiate {m} from {val}"

/-- Side conditions helper for closed proof obligations (these needn't be
xfer goals). -/
def hypothesis? (t : Expr) : MetaM (Option Expr) := do
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    unless ty.hasExprMVar do
      if ← isDefEq ty t then return some h.toExpr
  return none

def progress (app : App) (solveSub : Expr → M Expr) : M Bool := do
  for m in app.args, bi in app.bis do
    if ← m.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType m)
    if bi.isInstImplicit && !t.hasExprMVar then
      if let .some inst ← trySynthInstance t then
        put m inst
        return true
    if ← ready t then
      put m (← solveSub t)
      return true
  -- No xfer goals ready; try side conditions
  for m in app.args do
    if ← m.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType m)
    if t.hasExprMVar then continue
    if ← isProp t then
      if let some val ← hypothesis? t then
        put m val
        return true
  return false

def solveApp (app : App) (solveSub : Expr → M Expr) : M (Expr × Expr) := do
  trace[xfer] "using {app.fn}"
  for _ in app.args do
    unless ← progress app solveSub do break
  let term ← instantiateMVars (mkAppN app.fn app.args)
  if term.hasExprMVar then
    let mut msg := m!"xfer: stuck on {term}"
    for m in app.args do
      unless ← m.mvarId!.isAssigned do
        msg := msg ++ m!"\n  {m} : {← inferType m}"
    throwError "{msg}\n(For relations without global rules, is [xfer_relation] set?)"
  return (term, ← instantiateMVars app.type)

partial def go (type : Expr) : M Expr := Meta.withIncRecDepth do
  let type := (← instantiateMVars type).consumeMData
  if let .forallE n d b bi := type then
    if d.hasExprMVar then throwError "xfer: binder type unknown: {d}"
    return ← withLocalDecl n bi d fun x => do
      mkLambdaFVars #[x] (← go (b.instantiate1 x))
  withTraceNodeBefore `xfer (fun _ => return m!"{type}") do
    let some g := view? type | throwError "xfer: not a relation application: {type}"
    if g.src.hasExprMVar then throwError "xfer: source not determined in {type}"
    let q ← query type
    let (term,ty) ← match (← get)[q]? with
      | some none => throwError "xfer: loop at {type}"
      | some (some r) =>
        trace[xfer] "cached"
        pure r
      | none =>
        modify (·.insert q none)
        let some app ← pick? g | throwError "xfer: no rule matched {type} (key {← key g.src})"
        let r ← solveApp app go
        modify (·.insert q (some r))
        pure r
    if type.hasExprMVar then
      unless ← pat type ty do discard <| pat type ty
    unless ← isDefEq (← instantiateMVars type) ty do
      throwError "xfer: produced\n  {ty}\ninstead of\n  {type}"
    return term

public section

/-- Prove or synthesize a term of the given type. The caller can set
`withAssignableSyntheticOpaque` (as in the tactic). The returned term should
have no expression metavariables, but check separately whether the original
type has remaining unassigned metavariables (as can happen due to proof
irrelevance). -/
def solve (type : Expr) (transparency : TransparencyMode := .instances) : MetaM Expr :=
  withFreshCache <| withConfig (fun cfg => { cfg with
    transparency
    foApprox := false, constApprox := false, quasiPatternApprox := false }) do
    withOptions (backward.isDefEq.respectTransparency.types.set · true) do
      let term ← (go type).run' ∅
      let ty ← inferType term
      unless ← isDefEq (← instantiateMVars type) ty do
        throwError "xfer: final unification failed between {type} and {ty}"
      return term

open Lean.Elab.Tactic in
/-- Solve a transport goal by recursive rule application guided by the
source (penultimate argument). See BSD/Cat/Xfer.lean. -/
elab &"xfer" : tactic =>
  liftMetaTactic fun g => g.withContext <| withAssignableSyntheticOpaque do
    let term ← solve (← g.getType)
    put (mkMVar g) term
    return []

open Lean.Elab.Term in
/-- `xfer% type` produces a term of the given type via `xfer` (can infer
placeholders `_` in this type). -/
elab:max "xfer% " t:term : term => do
  let type ← withSynthesize <| elabType t
  let term ← solve type
  mkExpectedTypeHint term (← instantiateMVars type)

end

end OAI.NumberTheory.BSD.Xfer
