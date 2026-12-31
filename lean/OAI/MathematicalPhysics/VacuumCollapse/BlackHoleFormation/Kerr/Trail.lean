module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrLead
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse.Parser
public meta import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse.Parser
public meta import Mathlib.Tactic.Ring.Basic

/-!
# `trail`: infer leading coefficients

Syntax: `trail [h1, ...]`, optionally `unfolding [def1,...]`, optionally `exposing`.

```lean
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {f : Hy (E →L[ℝ] ℝ)} {s : Hy ℝ}
    {a : E} {g : E →L[ℝ] ℝ} (hx : Lead x s a) (hf : Near (𝓝 g) f) :
    Lead (f x • x) (s^2) (g a • a) := by
  trail [hx, hf]
```

* Goal and facts should have (exact syntactic) form `Lead x s a` or `Near (𝓝 a) x`
  (i.e. scale one). Normed spaces in `Type` with canonical instances available.
  No unresolved metavariables (except goal leading coefficient `a`).
* Works bottom-up through the expression `x` (at ultrafilter index `i`). Independent
  subexpressions are treated as scale-one constants. Otherwise, first attempts to match
  a fact; it can be universally quantified (parameters determined by match; use `@h`
  to include implicits); compares by definitional equality (`.implicit` transparency).
* If no fact matches, tries to recurse. Uses the same language as other field tactics,
  via `Jet.Parse.matchOp`; see in particular `[jet_rule]` and `[jet_def]`
  (`unfolding` allows more defs as if marked `[jet_def]`).
  Smooth operations require scale one. Jointly linear operations require same scale
  (bare zero operand allowed). Bilinear operations combine scales. Arrays require
  `Fintype`, uniform scale (if not one also `Nonempty`).
  Also supports norm, and on reals absolute value and natural power.
* Scales compared by definitional equality (`.implicit`), then ring normalization if
  needed. Final leading coefficient is matched by definitional equality; `exposing`
  produces a goal to equate it to the requested coefficient instead.

Assumes clean ordinary syntax with canonical ops and instances, as in the parser.
Unsupported uses may result in e.g. kernel errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Trail

set_option autoImplicit false

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff Topology

public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma linear (f : E → F) (hf : Jet.Linear f)
    (x : Hy E) (s : Hy ℝ) (a : E) (h : Lead x s a) : Lead (f x) s (f a) :=
  h.clm (IsBoundedLinearMap.toContinuousLinearMap f hf)

lemma smooth (f : E → F) (hf : ContDiff ℝ ∞ f)
    (x : Hy E) (a : E) (h : Lead x 1 a) : Lead (f x) 1 (f a) :=
  h.map hf.continuous.continuousAt

lemma joint (f : E → F → G) (hf : Jet.Joint f)
    (x : Hy E) (s : Hy ℝ) (a : E) (h : Lead x s a)
    (y : Hy F) (b : F) (k : Lead y s b) :
    Lead (f x y) s (f a b) :=
  linear (Function.uncurry f) hf _ s _ (h.prodMk k)

lemma bilinear (f : E → F → G) (hf : Jet.Bilinear f)
    (x : Hy E) (s : Hy ℝ) (a : E) (h : Lead x s a)
    (y : Hy F) (t : Hy ℝ) (b : F) (k : Lead y t b) :
    Lead (f x y) (s*t) (f a b) :=
  (h.clm (IsBoundedBilinearMap.toContinuousLinearMap hf)).clm_apply k

lemma replaceX (x y : Hy E) (s : Hy ℝ) (a : E) (e : ∀ [UIdx], x = y)
    (h : Lead y s a) : Lead x s a :=
  h.congr (.of_forall e.symm)

lemma rescale (x : Hy E) (s : Hy ℝ) (a : E) (h : Lead x s a) (t : Hy ℝ)
    (e : ∀ [UIdx], s = t) : Lead x t a :=
  h.congr_scale (.of_forall e)

lemma ofNear (x : Hy E) (a : E) (h : Near (𝓝 a) x) : Lead x 1 a := lead_one.mpr h

lemma asNear (x : Hy E) (a : E) (h : Lead x 1 a) : Near (𝓝 a) x := lead_one.mp h

lemma finish (x : Hy E) (s : Hy ℝ) (a : E) (h : Lead x s a) (b : E) (e : a = b) : Lead x s b :=
  e ▸ h

lemma pi (ι : Type) [Fintype ι] (x : Hy (ι → E)) (s : Hy ℝ) (a : ι → E)
    (h : ∀ j, Lead (x j) s (a j)) (hs : Nonempty ι) : Lead x s a :=
  .pi (h hs.some).pos h

lemma piOne (ι : Type) [Fintype ι] (x : Hy (ι → E)) (a : ι → E)
    (h : ∀ j, Lead (x j) 1 (a j)) : Lead x 1 a :=
  .pi (.of_forall one_pos) h

lemma elimLeft (s : ℝ) : 1 * s = s := one_mul s
lemma elimRight (s : ℝ) : s * 1 = s := mul_one s
lemma elimPow (n : ℕ) : (1 : ℝ)^n = 1 := one_pow n

end

public meta section

open Lean Meta Elab Tactic
open Jet.Parse

open Qq

/- Parse facts and goal syntactically (`statement`). Under `[i : UIdx]`, recursively
solve for a subexpression `e` varying with `i` (`inferCore`, `inferOp`). We also open
binders for array indices, whose types have to be independent of `i`. Produce a proof
of a Lead statement (abstracting `i` in the expression and scale; coefficient and proof
independent of `i`). Direct application of the lemmas above; as in `matchOp` we construct
proof terms raw, working with canonical instances. -/

private structure Result where
  E : Space
  x : Expr                -- Hy E
  s : Expr                -- scale (body at i)
  a : Expr                -- coefficient
  proof : Expr            -- proof of Lead x s a
  deriving Inhabited

private def real : Expr := mkConst ``Real
private def uidx : Expr := mkConst ``UIdx
private def one : Expr := q((1 : ℝ))

private def hy (i x : Expr) : Expr :=
  mkLambda `i .instImplicit uidx (x.abstract #[i])

private def app0 (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst n [.zero]) args

private def Result.args (i : Expr) (r : Result) : Array Expr :=
  #[r.x, hy i r.s, r.a, r.proof]

private def Result.rescaleWith (i : Expr) (r : Result) (t e : Expr) : Result :=
  { r with s := t, proof := ctor ``rescale (r.E.args ++ r.args i ++ #[hy i t, hy i e]) }

private def Result.rescale (i : Expr) (r : Result) (t : Expr) : MetaM Result := do
  if r.s == t || (← isDefEq r.s t) then return { r with s := t }
  let g ← mkFreshExprMVar (← mkEq r.s t)
  try
    Mathlib.Tactic.AtomM.run .implicit (Mathlib.Tactic.Ring.proveEq g.mvarId!)
  catch e =>
    throwError "trail: scales differ:\n{r.s}\nversus\n{t}\n{e.toMessageData}"
  return r.rescaleWith i t (← instantiateMVars g)

private structure Statement where
  ty : Expr
  x : Expr
  s? : Option Expr
  a : Expr

private def statement (t : Expr) : MetaM Statement :=
  match_expr t with
  | Lead E _ _ x s a => return ⟨E, x, s, a⟩
  | Near E l x =>
    if l.isAppOfArity ``nhds 3 then return ⟨E, x, none, l.appArg!⟩
    else throwError "trail: expected nhds in {t}"
  | _ => throwError "trail: expected Lead or Near, got {t}"

private structure Fact where
  proof : Expr
  type : Expr

private def factResult? (i : Expr) (E : Space) (x : Expr) (fact : Fact) :
    MetaM (Option Result) := withNewMCtxDepth do
  let (ms, _, t) ← forallMetaTelescope fact.type
  let st ← statement t
  unless ← isDefEqGuarded st.x x do return none
  let pf ← instantiateMVars (mkAppN fact.proof ms)
  if pf.hasMVar || pf.containsFVar i.fvarId! then return none
  let a ← instantiateMVars st.a
  if let some s := st.s? then
    return some ⟨E, x, (mkApp (← instantiateMVars s) i).headBeta, a, pf⟩
  else
    return some ⟨E, x, one, a, ctor ``ofNear (E.args ++ #[x, a, pf])⟩

private def zero? (i e : Expr) : Bool :=
  !(e.containsFVar i.fvarId!) && e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.rawNatLit? == some 0

private def zeroResult (i : Expr) (E : Space) (e : Expr) (other : Result) : Result :=
  let pos := app0 ``Lead.pos (other.E.args ++ other.args i)
  ⟨E, hy i e, other.s, e, app0 ``Lead.zero (E.args ++ #[hy i other.s, pos])⟩

private abbrev Cache := Std.HashMap Expr Result
private abbrev M := StateRefT Cache MetaM
private abbrev Recur := Space → Expr → M Result

private def special? (i : Expr) (E : Space) (e : Expr) (recFn : Recur) : M (Option Result) := do
  let x := hy i e
  if e.isAppOfArity ``Norm.norm 3 && !(e.appFn!.containsFVar i.fvarId!) then
    let F ← Space.ofTy e.appFn!.appFn!.appArg!
    let r ← recFn F e.appArg!
    let pf := app0 ``Lead.norm (F.args ++ #[hy i r.s, r.x, r.a, r.proof])
    return some ⟨E, x, r.s, mkApp e.appFn! r.a, pf⟩
  if e.isAppOfArity ``abs 4 && (← isDefEq E.ty real) && !(e.appFn!.containsFVar i.fvarId!) then
    let r ← recFn E e.appArg!
    return some ⟨E, x, r.s, mkApp e.appFn! r.a, ctor ``Lead.abs #[hy i r.s, r.x, r.a, r.proof]⟩
  if e.isAppOfArity ``HPow.hPow 6 then
    let f := e.appFn!.appFn!
    let n := e.appArg!
    if !f.containsFVar i.fvarId! && !n.containsFVar i.fvarId! &&
        (← isDefEq E.ty real) && (← isDefEq e.getAppArgs[0]! real) &&
        (← isDefEq e.getAppArgs[1]! (mkConst ``Nat)) then
      let r ← recFn E e.appFn!.appArg!
      let g : Result := ⟨E, x, mkApp2 f r.s n, mkApp2 f r.a n,
        ctor ``Lead.pow #[hy i r.s, r.x, r.a, r.proof, n]⟩
      if ← isDefEq r.s one then return some (g.rescaleWith i one (ctor ``elimPow #[n]))
      return some g
  return none

private def inferOp (cfg : Jet.Parse.Config) (i : Expr) (E : Space) (e : Expr) (recFn : Recur) :
    M Result := do
  let x := hy i e
  match ← matchOp cfg (· == i.fvarId!) e with
  | .linear u a =>
    let r ← recFn u.src a
    return ⟨E, x, r.s, mkApp u.f r.a, ctor ``linear (u.args ++ #[u.f, u.h] ++ r.args i)⟩
  | .smooth u a =>
    let r ← (← recFn u.src a).rescale i one
    return ⟨E, x, one, mkApp u.f r.a, ctor ``smooth (u.args ++ #[u.f, u.h, r.x, r.a, r.proof])⟩
  | .joint u a b =>
    let (r,t) ←
      if zero? i a then do
        let t ← recFn u.src2 b
        pure (zeroResult i u.src1 a t, t)
      else do
        let r ← recFn u.src1 a
        if zero? i b then pure (r, zeroResult i u.src2 b r)
        else pure (r, ← (← recFn u.src2 b).rescale i r.s)
    let pf := ctor ``joint (u.args ++ #[u.f, u.h] ++ r.args i ++ #[t.x, t.a, t.proof])
    return ⟨E, x, r.s, mkApp2 u.f r.a t.a, pf⟩
  | .bilinear u a b =>
    let r ← recFn u.src1 a
    let t ← recFn u.src2 b
    let pf := ctor ``bilinear (u.args ++ #[u.f, u.h] ++ r.args i ++ t.args i)
    let g : Result := ⟨E, x, ← mkMul r.s t.s, mkApp2 u.f r.a t.a, pf⟩
    if ← isDefEq r.s one then return g.rescaleWith i t.s (ctor ``elimLeft #[t.s])
    if ← isDefEq t.s one then return g.rescaleWith i r.s (ctor ``elimRight #[r.s])
    return g
  | .change e' h? =>
    let r ← recFn E e'
    let pf := match h? with
      | none => r.proof
      | some h => ctor ``replaceX (E.args ++ #[x, r.x, hy i r.s, r.a, hy i h, r.proof])
    return ⟨E, x, r.s, r.a, pf⟩
  | .atom => throwError "trail: no fact or rule matches {e}"
  | .pi idx F name body =>
    let cache ← get
    let (s,a,h) ← withLocalDeclD name idx.ty fun j => do
      let r ← recFn F (body.instantiate1 j)
      if r.s.containsFVar j.fvarId! then
        throwError "trail: scale {r.s} depends on index {j}"
      return (r.s, ← mkLambdaFVars #[j] r.a, ← mkLambdaFVars #[j] r.proof)
    set cache
    let args := F.args ++ idx.args ++ #[x]
    if ← isDefEq s one then
      return ⟨E, x, one, a, ctor ``piOne (args ++ #[a, h])⟩
    let ne ← synthInstance (mkApp (mkConst ``Nonempty [.succ .zero]) idx.ty)
    return ⟨E, x, s, a, ctor ``pi (args ++ #[hy i s, a, h, ne])⟩

private partial def inferCore (cfg : Jet.Parse.Config) (facts : Array Fact)
    (i : Expr) (E : Space) (e : Expr) : M Result := do
  if let some r := (← get)[e]? then return r
  let r ← go
  modify (·.insert e r)
  return r
where
  go : M Result := do
    let x := hy i e
    if !e.containsFVar i.fvarId! then
      return ⟨E, x, one, e, app0 ``Lead.const (E.args.push e)⟩
    if let some r ← facts.findSomeM? (fun f => liftM (factResult? i E x f)) then return r
    let recFn E e := withIncRecDepth <| inferCore cfg facts i E e
    if let some r ← special? i E e recFn then return r
    inferOp cfg i E e recFn

-- Run under fresh metavariable depth with only the coefficient of the goal allowed
-- to have metavariables; return metavariable-free result.

private def inferGoal (cfg : Jet.Parse.Config) (facts : Array Fact) (st : Statement) :
    MetaM (Space × Expr × Expr × Expr) :=
  withImplicit <| withNewMCtxDepth do
    if st.ty.hasMVar || st.x.hasMVar || st.s?.any (·.hasMVar) then
      throwError "trail: unresolved metavariables in expression, type or scale"
    let E ← Space.ofTy st.ty
    withLocalDecl `i .instImplicit uidx fun i => do
      let r ← (inferCore cfg facts i E (mkApp st.x i).headBeta).run' {}
      let t := (st.s?.map fun s => (mkApp s i).headBeta).getD one
      let r ← r.rescale i t
      let clean (e : Expr) : MetaM Expr := do
        let e ← instantiateMVars e
        if e.hasMVar || e.hasLooseBVars || e.containsFVar i.fvarId! then
          throwError "trail: unresolved or index-dependent expression {e}"
        return e
      return (⟨E.ty, ← clean E.n, ← clean E.s⟩, hy i t, ← clean r.a, ← clean r.proof)

private def runTrail (cfg : Jet.Parse.Config) (facts : Array Fact) (giveGoal : Bool)
    (g : MVarId) : MetaM (List MVarId) := do
  let st ← statement (← instantiateMVars (← g.getType))
  let (E, s, a, h) ← inferGoal cfg facts st
  let mut proof := h
  let mut goals := []
  if giveGoal then
    let eq ← mkFreshExprSyntheticOpaqueMVar (← mkEq a st.a) (← g.getTag)
    goals := [eq.mvarId!]
    proof := ctor ``finish (E.args ++ #[st.x, s, a, h, st.a, eq])
  else
    unless ← isDefEq a st.a do
      throwError "trail: coefficient doesn't match (use 'exposing' to get goal):\n{a}\nversus\n{st.a}"
  if st.s?.isNone then
    proof := ctor ``asNear (E.args ++ #[st.x, st.a, proof])
  if (← g.isAssignedOrDelayedAssigned) || !(← g.checkedAssign proof) then
    throwError "trail: assignment failed"
  return goals

private def elabFact (stx : Term) : TacticM Fact := withRef stx do
  let proof ← instantiateMVars (← elabTerm stx none)
  let type ← instantiateMVars (← inferType proof)
  if proof.hasMVar || type.hasMVar then
    throwError "trail: unresolved metavariables in input"
  withImplicit <|
    forallTelescopeReducing type fun _ t => discard (statement t)
  return ⟨proof, type⟩

/-- Infer leading coefficients from facts. -/
scoped syntax (name := trailTac) &"trail" " [" term,* "]"
  (ppSpace &"unfolding" " [" ident,* "]")? (ppSpace &"exposing")? : tactic

elab_rules : tactic
  | `(tactic| trail [$hs,*] $[unfolding [$ids,*]]? $[exposing%$tk]?) => withMainContext do
    let facts ← hs.getElems.mapM elabFact
    let names ← (ids.map (·.getElems) |>.getD #[]).mapM (realizeGlobalConstNoOverloadWithInfo ·)
    liftMetaTactic (runTrail { unfold := names.contains } facts tk.isSome)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Trail
