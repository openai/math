module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# A tactic for smoothness in coordinates

See the docstring of `smooth_at`.

```lean
open scoped ContDiff Matrix Matrix.Norms.Elementwise
sb_fix_matrix
example {x : V 4} {g : V 4 → Mat 4 4} (hg : ContDiffAt ℝ 3 g x)
    (h : (g x).det ≠ 0) :
    ContDiffAt ℝ 1 (fun y => ∑ i, (g y)⁻¹ * pd i g y) x := by
  smooth_at <;> first | exact h | decide
```
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

set_option autoImplicit false

public section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-! ### A few more rules for smoothness -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {n : ℕ∞ω} {x : E} {ι κ : Type*}

variable {f g : E → F} {a b : E → ℝ}

theorem real_mul (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y => a y * b y) x :=
  ha.mul hb

theorem real_smul (ha : ContDiffAt ℝ n a x) (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => a y • f y) x :=
  ha.smul hf

theorem real_div_const (ha : ContDiffAt ℝ n a x) (c : ℝ) :
    ContDiffAt ℝ n (fun y => a y / c) x :=
  ha.div_const c

theorem real_div (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (hne : b x ≠ 0) :
    ContDiffAt ℝ n (fun y => a y / b y) x :=
  ha.div hb hne

theorem real_inv (ha : ContDiffAt ℝ n a x) (hne : a x ≠ 0) :
    ContDiffAt ℝ n (fun y => (a y)⁻¹) x :=
  ha.inv hne

theorem add_pi (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (f + g) x :=
  hf.add hg

theorem neg_pi (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (-f) x :=
  hf.neg

theorem sub_pi (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (f - g) x :=
  hf.sub hg

theorem smul_pi (ha : ContDiffAt ℝ n a x) (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (a • f) x :=
  ha.smul hf

theorem const_smul_pi (c : ℝ) (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (c • f) x :=
  real_smul contDiffAt_const hf

theorem mul_pi (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (a * b) x :=
  ha.mul hb

theorem pow_pi (ha : ContDiffAt ℝ n a x) (k : ℕ) :
    ContDiffAt ℝ n (a ^ k) x :=
  ha.pow k

variable [Fintype ι] [Fintype κ]

theorem vector_eval {f : E → ι → F} (hf : ContDiffAt ℝ n f x) (i : ι) :
    ContDiffAt ℝ n (fun y => f y i) x :=
  contDiffAt_pi.mp hf i

theorem vector_intro {f : E → ι → F} (hf : ∀ i, ContDiffAt ℝ n (fun y => f y i) x) :
    ContDiffAt ℝ n f x :=
  contDiffAt_pi.mpr hf

theorem matrix_eval {A : E → Matrix ι κ F} (hA : ContDiffAt ℝ n A x) (i : ι) :
    ContDiffAt ℝ n (fun y => A y i) x :=
  vector_eval (f := A) hA i

theorem matrix_intro {A : E → Matrix ι κ F}
    (hA : ∀ i, ContDiffAt ℝ n (fun y => A y i) x) :
    ContDiffAt ℝ n A x :=
  vector_intro (f := A) hA

theorem matrix_of {A : E → ι → κ → F}
    (hA : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => Matrix.of (A y)) x :=
  hA

theorem ite_rule (p : Prop) [Decidable p] (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => if p then f y else g y) x := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using hf
  · simpa only [ite_eq_right hp] using hg

theorem matrix_trace {A : E → Matrix ι ι ℝ} (hA : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => (A y).trace) x :=
  ContDiffAt.sum fun i _ => hA.matrix_elem i i

theorem vector_single [DecidableEq ι] (i : ι) (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => (Pi.single i (f y) : ι → F)) x :=
  hf.continuousLinearMap_comp (ContinuousLinearMap.single ℝ (fun _ => F) i)

theorem vector_cons {k : ℕ} {g : E → Fin k → F}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => (Fin.cons (f y) (g y) : Fin (k + 1) → F)) x := by
  refine vector_intro fun i => ?_
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hf
  | succ i => simpa only [Fin.cons_succ] using vector_eval hg i

section
variable [DecidableEq ι] {z : ι → ℝ} {u : (ι → ℝ) → F} {v : (ι → ℝ) → κ → ℝ}

theorem partial_rule (i : ι) (hu : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (pd i u) z :=
  hu.pd i le_rfl

theorem partials_rule (l : List ι) (hu : ContDiffAt ℝ (n + l.length) u z) :
    ContDiffAt ℝ n (pds l u) z :=
  hu.pds l le_rfl

theorem jacmat_rule (hv : ContDiffAt ℝ (n + 1) v z) :
    ContDiffAt ℝ n (jacmat v) z :=
  hv.jacmat le_rfl

end

theorem deriv_rule {f : ℝ → F} {x : ℝ} (hf : ContDiffAt ℝ (n + 1) f x) :
    ContDiffAt ℝ n (deriv f) x :=
  hf.fderiv_right_succ.clm_apply contDiffAt_const

end

/-! ### Tactic -/

meta section
open Lean Meta

-- Reduce just enough to recognize a function at the head of a lambda body.

private def headStep? (e : Expr) : Option Expr :=
  let push (f : Expr) := some (mkAppN f e.getAppArgs)
  match e.getAppFn with
  | .mdata _ f => push f
  | .letE _ _ v b _ => push (b.instantiate1 v)
  | .lam .. => if e.isApp then some e.headBeta else none
  | .const ``Function.comp _ =>
    match e.getAppArgs.toList with
    | _ :: _ :: _ :: f :: g :: x :: rest => some (rest.foldl mkApp (mkApp f (mkApp g x)))
    | _ => none
  | .const ``id _ =>
    match e.getAppArgs.toList with
    | _ :: x :: rest => some (rest.foldl mkApp x)
    | _ => none
  | _ => none

private def reduceHead (e : Expr) : Expr := Id.run do
  let mut e := e
  for _ in [:128] do
    let some e' := headStep? e | break
    e := e'
  return e

-- View on `ContDiffAt` (or `ContDiff` if base point absent).

private structure CD where
  levels : List Level
  spaces : Array Expr
  n : Expr
  f : Expr
  at? : Option Expr

private def cd? (t : Expr) : Option CD := do
  let t := t.consumeMData
  guard (t.isAppOfArity ``ContDiffAt 11 || t.isAppOfArity ``ContDiff 10)
  let args := t.getAppArgs
  return ⟨t.getAppFn.constLevels!, args.extract 0 8, args[8]!, args[9]!, args[10]?⟩

-- Weak-head-reduced body, with one additional bound variable.

private def body (g : CD) : Expr :=
  reduceHead (mkApp (g.f.liftLooseBVars 0 1) (.bvar 0))

private def key (e : Expr) : Expr × Nat :=
  let head :=
    match e.getAppFn with
    | .const n _ => mkConst n
    | .fvar i => mkFVar i
    | .bvar i => Expr.bvar i
    | _ => mkSort 0 -- lambdas etc.
  (head, e.getAppNumArgs)

private abbrev Rules := Std.HashMap (Expr × Nat) (Array Expr)

private def builtin : List Name := [
  ``ContDiffAt.add, ``ContDiffAt.neg, ``ContDiffAt.sub,
  ``real_mul, ``ContDiffAt.matrix_mul, ``ContDiffAt.mul,
  ``real_smul, ``real_div_const, ``real_div, ``real_inv, ``ContDiffAt.pow,
  ``ContDiffAt.sum, ``ContDiffAt.fst, ``ContDiffAt.snd, ``ContDiffAt.prodMk,
  ``ContDiffAt.tx, ``ContDiffAt.sp, ``matrix_of,
  ``ContDiffAt.matrix_transpose, ``ContDiffAt.matrix_mulVec,
  ``ContDiffAt.dotProduct, ``ContDiffAt.matrix_det, ``ContDiffAt.matrix_inv,
  ``ContDiffAt.clm_apply, ``ContDiffAt.clm_comp, ``ContinuousLinearEquiv.contDiff,
  ``ContDiffAt.exp, ``ContDiffAt.log, ``ContDiffAt.sqrt, ``ContDiffAt.cos, ``ContDiffAt.sin,
  ``ite_rule, ``matrix_trace, ``vector_single, ``vector_cons,
  ``ContDiffAt.prodMap', ``ContDiffAt.fderiv_right_succ,
  ``partial_rule, ``partials_rule, ``deriv_rule, ``jacmat_rule,
  ``add_pi, ``neg_pi, ``sub_pi, ``smul_pi, ``const_smul_pi,
  ``mul_pi, ``pow_pi, ``ContDiffAt.div, ``ContDiffAt.inv]

-- Rule Exprs are fvars or constants represented without universe arguments.

private def addRule (rules : Rules) (lemmaExpr : Expr) (optional := false) : MetaM Rules := do
  let t ←
    if let .const n _ := lemmaExpr then pure (← getConstInfo n).type
    else instantiateMVars (← inferType lemmaExpr)
  if !t.hasExprMVar then
    if let some g := cd? t.getForallBody then
      let k := key (body g)
      return rules.insert k ((rules.getD k #[]).push lemmaExpr)
  unless optional do
    throwError "expected rule concluding ContDiffAt or ContDiff with no unresolved goals"
  return rules

private def mkRules (extra : Array Expr) (locals : Bool) : MetaM Rules := do
  let mut rules := {}
  for lemmaExpr in extra do rules ← addRule rules lemmaExpr
  if locals then
    for i in (← getLCtx).getFVarIds.reverse do
      unless (← i.getDecl).isImplementationDetail do rules ← addRule rules (mkFVar i) true
  for n in builtin do rules ← addRule rules (mkConst n)
  return rules

/-! #### Matching -/

private structure Step where
  holes : Array MVarId
  proof : Expr

private def parts (k : Nat) (e : Expr) : Array Expr :=
  (e.getBoundedAppArgs k).push (e.getBoundedAppFn k)

/--
Try one rule. Match the bodies under one lambda argument, unifying the last
`k` app arguments separately before the function itself. Usually `k` is
the number of app args; smaller for e.g. composition. This nudges unification
towards the higher-order patterns we have in mind.
-/
private def matchRule (g : CD) (e : Expr) (k : Nat) (rule : Expr) : MetaM Step := do
  let rule ← if let .const n _ := rule then mkConstWithFreshMVarLevels n else pure rule
  let (args, bis, type) ← forallMetaTelescope (← instantiateMVars (← inferType rule))
  let some pat := cd? type | failure
  let pp := parts k (body pat)
  let qq := parts k e
  guard (pp.size == qq.size)
  for p in pp, q in qq do
    guard (!q.hasLooseBVars || p.hasLooseBVars)
    if p.consumeMData.isBVar then guard (reduceHead q).isBVar
  let synth : MetaM Unit := do
    for a in args, bi in bis do
      let m := a.mvarId!
      if bi.isInstImplicit && !(← m.isAssigned) then
        m.withContext do
          let type ← instantiateMVars (← m.getType)
          if !type.hasExprMVar then
            if let .some v ← trySynthInstance type then m.assign v
  let unify (p q : Expr) : MetaM Unit := do
    unless ← isDefEq p q do
      synth
      guard (← isDefEq p q)
  -- First match the domain, codomain and normed space structures.
  for i in [0, 2, 5] do guard (← isDefEq pat.spaces[i]! g.spaces[i]!)
  for i in [1, 3, 4, 6, 7] do unify pat.spaces[i]! g.spaces[i]!
  -- Match function and base point.
  withLocalDeclD `x g.spaces[2]! fun x =>
    for p in pp, q in qq do unify (p.instantiate1 x) (q.instantiate1 x)
  let some base := g.at? | failure
  if let some y := pat.at? then guard (← isDefEq (reduceHead y) (reduceHead base))
  let sameN ← isDefEqD pat.n g.n
  synth
  -- Check instantiation was successful: only independent premises left.
  let mut holes := #[]
  for a in args, bi in bis do
    if !(← a.mvarId!.isAssigned) then
      guard (!bi.isInstImplicit)
      let type ← instantiateMVars (← a.mvarId!.getType)
      guard (!type.hasExprMVar)
      guard (← isProp type)
      a.mvarId!.setKind .syntheticOpaque
      holes := holes.push a.mvarId!
    else guard (!(← instantiateMVars a).hasExprMVar)
  let mut proof := mkAppN rule args
  let extend (name : Name) (args : Array Expr) :=
    mkAppN (mkConst name g.levels) (g.spaces ++ #[g.f, base] ++ args)
  if pat.at?.isNone then proof := extend ``ContDiff.contDiffAt #[pat.n, proof]
  if !sameN then
    proof := extend ``ContDiffAt.of_le #[g.n, pat.n, proof]
    let .forallE _ t _ _ ← inferType proof | failure
    guard (!(← instantiateMVars t).hasExprMVar)
    let le ← mkFreshExprSyntheticOpaqueMVar t
    holes := holes.push le.mvarId!
    proof := mkApp proof le
  return ⟨holes, proof⟩

private def step? (rules : Rules) (g : CD) : MetaM (Option Step) := do
  if g.at?.isNone then return none
  let isMatrix (t : Expr) : MetaM Bool := do
    let t ← withTransparency .implicit (whnf t)
    return t.isAppOf ``Matrix
  let e := body g
  let special (k : Nat) (name : Name) := observing? <| matchRule g e k (mkConst name)
  if !e.hasLooseBVars then return ← special 0 ``contDiffAt_const
  if e.isBVar then return ← special 0 ``contDiffAt_id
  for r in rules.getD (key e) #[] do
    if let some step ← observing? <| matchRule g e e.getAppNumArgs r then return some step
  -- Fallback decompositions.
  match e with
  | .lam .. =>
    special 0 (if ← isMatrix g.spaces[5]! then ``matrix_intro else ``vector_intro)
  | .app f z =>
    if !z.hasLooseBVars then
      let isMat ← withLocalDeclD `x g.spaces[2]! fun x => do
        isMatrix (← inferType (f.instantiate1 x))
      special 1 (if isMat then ``matrix_eval else ``vector_eval)
    else if !f.hasLooseBVars && !z.consumeMData.isBVar then special 1 ``ContDiffAt.comp
    else return none
  | _ => return none

/-! #### Solver -/

private structure State where
  debt : Array MVarId := #[]
  cache : Std.HashMap Expr (Option Expr) := {}

-- Cache results (without leaking them across binder scopes); make unresolved
-- leaves into tactic goals as we go.

private partial def solve (rules : Rules) (t : Expr) (firstStep := false) :
    StateT State MetaM Expr := mapMetaM withIncRecDepth do
  let t := t.consumeMData
  if let some hit := (← get).cache[t]? then
    if let some p := hit then return p else throwError "recursive rule? repeated goal {t}"
  modify fun s => { s with cache := s.cache.insert t none }
  let build : StateT State MetaM Expr := do
    if let some g := cd? t then
      if let some step ← step? rules g then
        for hole in step.holes do
          hole.assign (← solve rules (← instantiateMVars (← hole.getType)))
        return step.proof
    if let .forallE n a b bi := t then
      if b.getForallBody.isAppOf ``ContDiffAt then
        let cache := (← get).cache
        return ← withLocalDecl (← mkFreshUserName n) bi a fun x => do
          let p ← solve rules (b.instantiate1 x)
          modify fun s => { s with cache }
          mkLambdaFVars #[x] p
    if firstStep then throwError "no applicable smoothness rule"
    let m ← mkFreshExprSyntheticOpaqueMVar t
    modify fun s => { s with debt := s.debt.push m.mvarId! }
    pure m
  let p ← build
  modify fun s => { s with cache := s.cache.insert t (some p) }
  return p

open Elab Tactic

/--
For smoothness goals in coordinates, `ContDiffAt ℝ n f x`.
`smooth_at` recursively decomposes the expression for `f` and uses local hypotheses.
Returns side goals (e.g. nonvanishing, or smoothness of an unknown factor).

* Uses rules in order: syntactic constant/identity, extra rules, local hypotheses
  (newest first), fixed builtin rules, generic decompositions. No backtracking.
  Fails if no rule makes progress on the initial goal.
* `smooth_at [h, some_lemma, ...]` supplies extra rules. `smooth_at only [...]` skips
  the automatic local hypotheses step.
* Each rule ends with `ContDiffAt` or `ContDiff` (it can have binders; remaining
  premises after matching should be Props not depending on each other). Any smoothness
  order: may return a side goal `n ≤ m` (even if false; e.g. if there are two relevant
  hypotheses, specify the better one).
* Matches on head and arity of `f y` (after head reduction: beta, let within
  term, saturated `id` and composition). Then unification with mostly `.implicit`
  transparency; optional `semireducible` after `smooth_at` for stronger unification
  (can be slow).
* Builtins include arithmetic operations, finite sums, pairs, CLM evaluation,
  matrix operations (real, elementwise norm; `sb_fix_matrix` recommended), `tx`, `sp`,
  derivatives (including `pd`) with order loss. Generic decompositions: last-argument
  composition, coordinate projections and lambda construction of vectors and matrices.
* No unfolding in general; can use e.g. `unfold`, `change` first as needed. Avoid
  metavariables in goal. Not for e.g. manifolds, dependent vector spaces.
-/
scoped syntax &"smooth_at" (&" semireducible")? (&" only")? (" [" ident,* "]")? : tactic

elab_rules : tactic
| `(tactic| smooth_at $[semireducible%$semi]? $[only%$only]? $[[$extra,*]]?) => withMainContext do
  let ids := if let some extra := extra then extra.getElems else #[]
  let extra ← ids.mapM fun id => do
    let some e ← Term.resolveId? id (withInfo := true) | throwErrorAt id "unknown identifier"
    match e with
    | .fvar .. => return e
    | .const n _ => return mkConst n
    | _ => throwErrorAt id "expected lemma name"
  liftMetaTactic fun goal => withTransparency (if semi.isSome then .default else .implicit) do
    let rules ← mkRules extra only.isNone
    let t ← instantiateMVars (← goal.getType)
    if t.hasExprMVar then throwError "smooth_at: goal has metavariables"
    let (p, s) ← solve rules t true {}
    goal.assign p
    return s.debt.toList

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
