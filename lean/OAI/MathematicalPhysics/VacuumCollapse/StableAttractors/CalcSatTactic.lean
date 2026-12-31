module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
public meta import Lean.LabelAttribute
public meta import Lean.Meta.Sym.Eta
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Tactic `sati`

Structural solver for `Sat` goals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section

-- The metaprogram relies on universe argument order (first X's universe, then Y's)
-- and argument order in these four declarations.

variable {X Y : ℋ (Type*)}

/-- The function on sequences is induced pointwise by a sequence of functions. -/
@[expose] def Ptwise (f : (ℋ X) → (ℋ Y)) : Prop :=
  ∃ g : ℋ (X → Y), f = fun (x : ℋ X) [Cur] => g x

theorem Ptwise.mk (g : ℋ (X → Y)) : Ptwise fun x : ℋ X => g x := ⟨_, rfl⟩

theorem Ptwise.elim {f : (ℋ X) → (ℋ Y)} (hf : Ptwise f) (p : Prop)
    (k : ∀ g : ℋ (X → Y), (∀ x : ℋ X, ∀ [i : Cur], @f (@x) i = g x) → p) : p := by
  obtain ⟨g, rfl⟩ := hf
  exact k g (fun _ => rfl)

theorem Sat.of_ptwise {P : (ℋ Y) → Prop} (hp : Sat P)
    {f : (ℋ X) → (ℋ Y)} (hf : Ptwise f) :
    Sat fun x : ℋ X => P (f x) := by
  obtain ⟨_, rfl⟩ := hf
  exact hp.comp _

namespace Sat.Tactic

variable {P Q : (ℋ X) → Prop} {R : (ℋ X) → (ℋ Y) → Prop}

theorem ev_mk {p : (ℋ X) → (ℋ Prop)} (hp : Ptwise p) :
    Sat fun x : ℋ X => Ev (p x) := by
  obtain ⟨_, rfl⟩ := hp
  exact Sat.ev _

theorem not_ev_mk {p : (ℋ X) → (ℋ Prop)} (hp : Ptwise p) :
    Sat fun x : ℋ X => ¬ Ev (p x) := by
  obtain ⟨p, rfl⟩ := hp
  exact (Sat.ev (fun x => ¬ p x)).iff fun _ => Ev.not_iff

theorem notNot (h : Sat P) : Sat fun x : ℋ X => ¬¬ P x :=
  h.iff fun _ => not_not.symm

theorem notAnd (hp : Sat fun x : ℋ X => ¬ P x) (hq : Sat fun x : ℋ X => ¬ Q x) :
    Sat fun x : ℋ X => ¬ (P x ∧ Q x) :=
  (hp.or hq).iff fun _ => not_and_or.symm

theorem notOr (hp : Sat fun x : ℋ X => ¬ P x) (hq : Sat fun x : ℋ X => ¬ Q x) :
    Sat fun x : ℋ X => ¬ (P x ∨ Q x) :=
  (hp.and hq).iff fun _ => not_or.symm

theorem notImp (hp : Sat P) (hq : Sat fun x : ℋ X => ¬ Q x) :
    Sat fun x : ℋ X => ¬ (P x → Q x) :=
  (hp.and hq).iff fun _ => Classical.not_imp.symm

theorem notAllSeq (h : Sat fun z : ℋ (X × Y) => ¬ R z.1 z.2) :
    Sat fun x : ℋ X => ¬ ∀ y : ℋ Y, R x y :=
  (Sat.ex_seq (R := fun x y => ¬ R x y) h).iff fun _ => not_forall.symm

theorem notExSeq (h : Sat fun z : ℋ (X × Y) => ¬ R z.1 z.2) :
    Sat fun x : ℋ X => ¬ ∃ y : ℋ Y, R x y :=
  (Sat.all_seq (R := fun x y => ¬ R x y) h).iff fun _ => not_exists.symm

variable {ι : Type*} {S : ι → (ℋ X) → Prop}

theorem notAll [Finite ι] (h : ∀ i, Sat fun x : ℋ X => ¬ S i x) :
    Sat fun x : ℋ X => ¬ ∀ i, S i x :=
  (Sat.ex_finite h).iff fun _ => not_forall.symm

theorem notEx [Countable ι] (h : ∀ i, Sat fun x : ℋ X => ¬ S i x) :
    Sat fun x : ℋ X => ¬ ∃ i, S i x :=
  (Sat.all h).iff fun _ => not_exists.symm

-- Sequencing matters: handle quantification over proofs of a fixed Prop before trying
-- implication (so a proof hypothesis is available), then the Type cases (sequence
-- quantifiers before ordinary ones).

variable {p : Prop} {U : p → (ℋ X) → Prop}

theorem allProp (h : ∀ i, Sat (U i)) : Sat fun x : ℋ X => ∀ i, U i x :=
  (Sat.all (fun i : PLift p => h i.down)).iff fun _ =>
    ⟨fun h i => h ⟨i⟩, fun h i => h i.down⟩

theorem exProp (h : ∀ i, Sat (U i)) : Sat fun x : ℋ X => ∃ i, U i x :=
  (Sat.ex_finite (fun i : PLift p => h i.down)).iff fun _ =>
    ⟨fun ⟨i, h⟩ => ⟨i.down, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩

theorem notAllProp (h : ∀ i, Sat fun x : ℋ X => ¬ U i x) :
    Sat fun x : ℋ X => ¬ ∀ i, U i x :=
  (exProp h).iff fun _ => not_forall.symm

theorem notExProp (h : ∀ i, Sat fun x : ℋ X => ¬ U i x) :
    Sat fun x : ℋ X => ¬ ∃ i, U i x :=
  (allProp h).iff fun _ => not_exists.symm

open Lean Meta

meta section
open scoped Attributes

/-!
A greedy, top-down structural solver (`solve`). Intended for concrete goals,
not for instantiating unknowns.

* `Sat` steps: rules (the library rules above, user-supplied lemmas,
  hypotheses), then fallback unfolding.
* Auxiliary `Ptwise` goals (e.g., recognizing an internal predicate): by
  abstraction, with some preprocessing help.
* Otherwise: introduce binders, or try assumption.

### Rules

Collected once (including hypotheses, so the useful ones should already be
in scope); cheap prefilter by head symbol, actual matching in `applyRule`.
-/

/-- A rule returning `Sat`, indexed by predicate head (under at most
one leading negation). -/
scoped register_label_attr sat_rule

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.Tactic

private def basicRules : Array Name := #[
  ``ev_mk, ``not_ev_mk,
  ``Sat.and, ``Sat.or, ``notNot, ``notAnd, ``notOr,
  ``allProp, ``exProp, ``notAllProp, ``notExProp,
  ``Sat.imp, ``notImp,
  ``Sat.all_seq, ``Sat.ex_seq, ``notAllSeq, ``notExSeq,
  ``Sat.all, ``Sat.ex_finite, ``notAll, ``notEx]

/-- Key by polarity and head symbol. -/
private abbrev Key := Bool × Name

private def headNorm (e : Expr) : Expr := Id.run do
  let mut e := e
  for _ in [:64] do
    match e.getAppFn with
    | .mdata _ f => e := mkAppN f e.getAppArgs
    | .letE _ _ v b _ => e := mkAppN (b.instantiate1 v) e.getAppArgs
    | .lam .. =>
      if !e.isApp then break
      e := e.headBeta
    | _ => break
  return e

private def polarity (e : Expr) : Bool × Expr :=
  let e := headNorm e
  if e.isAppOfArity ``Not 1 then (true, headNorm e.appArg!) else (false, e)

private def key (e : Expr) : Key :=
  let (neg, p) := polarity e
  (neg, match p.getAppFn with
  | .const n _ => n
  | .fvar f => f.name
  | .forallE .. => `_forall
  | _ => .anonymous)

private structure Rule where
  proof : Name ⊕ FVarId
  comp : Bool -- also try pulling back along a pointwise map?

private abbrev Rules := Std.HashMap Key (Array Rule)

private def addRule (rules : Rules) (type : Expr) (rule : Rule) : Rules :=
  let result := headNorm type.getForallBody
  if result.isAppOfArity ``Sat 2 then
    let k := key (mkApp (result.appArg!.liftLooseBVars 0 1) (.bvar 0))
    rules.alter k fun rs => some ((rs.getD #[]).push rule)
  else rules

private def foreignPrivate (env : Environment) (n : Name) : Bool :=
  isPrivateName n && (env.getModuleIdxFor? n).isSome

private def collectRules : MetaM Rules := do
  let mut rules := ∅
  for f in (← getLCtx) do
    unless f.isImplementationDetail do
      rules := addRule rules (← instantiateMVars f.type) ⟨.inr f.fvarId, true⟩
  for n in ← labelled `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.Tactic.sat_rule do
    if let some info := (← getEnv).find? n then
      unless foreignPrivate (← getEnv) n do
        rules := addRule rules info.type ⟨.inl n, true⟩
  for n in basicRules do
    rules := addRule rules (← getConstInfo n).type ⟨.inl n, false⟩
  return rules

/-! ### Applying rules -/

private def seq (X : Expr) : Expr :=
  .forallE `i (mkConst ``Cur) (mkApp X (.bvar 0)) .instImplicit

/-- A function hole, optionally eta-expanded into a tuple of holes. -/
private partial def hole (X Y : Expr) (tuple : Bool) : MetaM Expr := withIncRecDepth do
  checkSystem "sati"
  let ty := headNorm (mkApp Y (.bvar 0))
  if tuple && ty.isAppOfArity ``Prod 2 then
    let lam := mkLambda `i .instImplicit (mkConst ``Cur)
    let A := lam ty.appFn!.appArg!
    let B := lam ty.appArg!
    let a ← hole X A tuple
    let b ← hole X B tuple
    withLocalDeclD `x (seq X) fun x =>
    withLocalDecl `i .instImplicit (mkConst ``Cur) fun i =>
      mkLambdaFVars #[x, i] <| mkApp4 (mkConst ``Prod.mk ty.getAppFn.constLevels!)
        (mkApp A i) (mkApp B i) (mkApp2 a x i) (mkApp2 b x i)
  else
    mkFreshExprMVar (← mkArrow (seq X) (seq Y))

/-- Apply a rule, optionally lifted through `Sat.of_ptwise`. Reject stray
metavariables and unsolved data arguments (heuristic). Intended for
rules where data parameters are fixed by the conclusion, remaining proof
goals independent. -/
private def applyRule (g : MVarId) (goal : Expr) (rule : Rule) (comp tuple : Bool) :
    MetaM (Array MVarId) := do
  let e ← match rule.proof with
    | .inl n => mkConstWithFreshMVarLevels n
    | .inr f => pure (mkFVar f)
  let (xs, bis, result) ← forallMetaTelescope (← Sym.etaReduceAll (← inferType e))
  let result := headNorm result
  unless result.isAppOfArity ``Sat 2 do failure
  let X := goal.appFn!.appArg!
  let Y := result.appFn!.appArg!
  let mut proof := mkAppN e xs
  let mut ms := xs
  let mut pred := result.appArg!
  if comp then
    -- Given `proof : Sat pred` on Y sequences (still partially unknown),
    -- instead prove `Sat (fun x => pred (f x))` on X sequences, for
    -- an unknown map `f` -- it should also be determined by matching
    -- the goal. Create the additional subgoal `Ptwise f`.
    let f ← hole X Y tuple
    if tuple && f.isMVar then failure
    let levels := goal.getAppFn.constLevels! ++ result.getAppFn.constLevels!
    let hf ← mkFreshExprMVar (mkApp3 (mkConst ``Ptwise levels) X Y f)
    proof := mkApp6 (mkConst ``of_ptwise levels) X Y pred proof f hf
    ms := ms.push hf
    pred ← withLocalDeclD `x (seq X) fun x =>
      mkLambdaFVars #[x] (pred.beta #[mkApp f x])
  else
    unless (← withImplicit <| isDefEq Y X) do failure
  unless (← withImplicit <| isDefEq (← Sym.etaReduceAll pred) goal.appArg!) do failure
  postprocessAppMVars `sati g xs bis (synthAssignedInstances := false)

  let mut subgoals := #[]
  for m in ms do
    unless ← m.mvarId!.isAssigned do
      unless ← isProp (← m.mvarId!.getType) do failure
      subgoals := subgoals.push m.mvarId!
  proof ← instantiateMVars proof
  -- No stray metavariables, especially from higher-order unification.
  if (proof.findMVar? (!subgoals.contains ·)).isSome then failure
  g.assign proof
  trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.Tactic] "applied {e} (compose: {comp}, tuple: {tuple})"
  return subgoals

/-- For each candidate, try directly; then, if permitted, also pulled
back along a pointwise map (two attempts: single metavariable, then tuple of
them if applicable, in case only the tuple components appear directly). -/
private def tryRules (g : MVarId) (goal : Expr) (rules : Array Rule) :
    MetaM (Option (Array MVarId)) := do
  for r in rules do
    if let some gs ← observing? (applyRule g goal r false false) then return some gs
    if r.comp then
      if let some gs ← observing? (applyRule g goal r true false) then return some gs
      if let some gs ← observing? (applyRule g goal r true true) then return some gs
  return none

/-! ### Fallback -/

/-- Recover a structure-Prop from a conjunction of its fields, when
the fields are independent. -/
private def structureIff? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const name us := e.getAppFn | return none
  unless isStructure (← getEnv) name do return none
  -- Don't get stuck expanding And if somehow its rule fails.
  if name == ``And then return none
  let ind ← getConstInfoInduct name
  if ind.numParams != e.getAppNumArgs then return none
  let [ctorName] := ind.ctors | return none
  if foreignPrivate (← getEnv) ctorName then return none
  let ctor := mkAppN (mkConst ctorName us) e.getAppArgs
  let mut t ← inferType ctor
  let mut ps := #[]
  while t.isForall do
    let p := t.bindingDomain!
    if p.hasLooseBVars then return none
    unless ← isProp p do return none
    ps := ps.push p
    t := t.bindingBody!
  unless t.getAppFn.isConstOf name do return none

  -- Conjunction terminated in True. Reverse: use projections from the structure.
  let h := mkBVar 0
  let (conj, rev) := ps.zipIdx.foldr (init := (mkConst ``True, mkConst ``True.intro))
    fun (p, i) (q, hq) =>
      (mkAnd p q, mkApp4 (mkConst ``And.intro) p q (.proj name i h) hq)
  -- Forward: constructor on projections from the conjunction.
  let (fwd, _) := ps.foldl (init := (ctor, h)) fun (f, r) _ =>
    (mkApp f (.proj ``And 0 r), .proj ``And 1 r)
  return some (conj, mkApp4 (mkConst ``Iff.intro) conj e
    (mkLambda `h .default conj fwd) (mkLambda `h .default e rev))

private def unfoldOne? (e : Expr) : MetaM (Option Expr) := do
  if let some e' ← reduceProj? e then return some e'
  if let some e' ← unfoldDefinition? e then return some e'
  let e' ← whnfCore e
  return if e' == e then none else some e'

/-- Fallback unfolding/structure decomposition. -/
private def fallback (g : MVarId) (goal : Expr) : MetaM MVarId := do
  let X := goal.appFn!.appArg!
  let pred := goal.appArg!
  let (pred', iff?) ← withLocalDeclD `x (seq X) fun x => do
    let (neg, e) := polarity (mkApp pred x)
    let wrap := if neg then mkNot else id
    if let some e' ← unfoldOne? e then
      return (← mkLambdaFVars #[x] (wrap e'), none)
    if let some (e', pf) ← structureIff? e then
      let pf ← if neg then mkAppM ``not_congr #[pf] else pure pf
      return (← mkLambdaFVars #[x] (wrap e'), some (← mkLambdaFVars #[x] pf))
    throwError "no rule to prove{indentExpr goal}"
  let goal' := mkApp goal.appFn! pred'
  let some pf := iff? | return ← g.replaceTargetDefEq goal'

  let h ← mkFreshExprMVar goal'
  g.assign (mkApp5 (mkConst ``Sat.iff goal.getAppFn.constLevels!) X pred' pred h pf)
  return h.mvarId!

/-! ### Pointwise subgoals

For `Ptwise f`, take a fresh index i and a fresh sequence x,
and try to abstract the neutral `@x i` out of `@f (@x) i`. If all x's
are used in this way, that directly gives a pointwise formula.

If needed, first simplify by local Ptwise hypotheses, or unfold wrappers.
-/

private def abstractIndex (x i v e : Expr) : Expr :=
  e.replace fun t =>
    if t.isApp && t.appFn!.consumeMData == x && t.appArg!.consumeMData == i then some v
    else none

private def ptAbs? (goal : Expr) : MetaM (Option Expr) := do
  let #[X, Y, f] := goal.getAppArgs | failure
  withLocalDecl `i .instImplicit (mkConst ``Cur) fun i =>
  withLocalDeclD `v (mkApp X i) fun v =>
  withLocalDeclD `x (seq X) fun x => do
    let e ← Core.betaReduce (mkApp2 f x i)
    let body := abstractIndex x i v e
    if body.containsFVar x.fvarId! then return none
    let u ← mkLambdaFVars #[i, v] body
    return some (mkApp3 (mkConst ``Ptwise.mk goal.getAppFn.constLevels!) X Y u)

/-- Try to make the abstraction succeed by unfolding subexpressions with
a syntactically visible i argument and an offending dependence on x. -/
private def ptExpand (goal : Expr) : MetaM Expr := do
  let #[X, _, f] := goal.getAppArgs | failure
  withLocalDeclD `x (seq X) fun x =>
  withLocalDecl `i .instImplicit (mkConst ``Cur) fun i => do
    let bad := fun e =>
      e.containsFVar x.fvarId! && (abstractIndex x i i e).containsFVar x.fvarId!

    let e ← transform (mkApp2 f x i)
      (pre := fun e => do
        unless bad e do return .done e
        let e' := headNorm e
        if e' != e then return .visit e'
        return .continue)
      (post := fun e => do
        if bad e && e.getAppArgs.any (fun a => a.consumeMData == i) then
          if let some e' ← unfoldOne? e then
            if e' != e then return .visit e'
        return .done e)
    return mkApp goal.appFn! (← mkLambdaFVars #[x, i] e)

/-- For each local `Ptwise f`, introduce a witness and equation
(`Ptwise.elim`). Use the equations as rewrite rules (towards
expressions that use the input only pointwise). -/
private def setupPt (g : MVarId) : MetaM (MVarId × Option Simp.Context) := do
  let mut g := g
  let mut thms : SimpTheorems := {}
  let mut any := false
  for f in (← getLCtx) do
    unless f.isImplementationDetail do
      let type ← instantiateMVars f.type
      if type.isAppOfArity ``Ptwise 3 then
        any := true
        let g' ← g.withContext do
          let e := mkApp2 (mkAppN (mkConst ``Ptwise.elim type.getAppFn.constLevels!)
            type.getAppArgs) f.toExpr (← g.getType)
          let t ← inferType e
          let m ← mkFreshExprMVar t.bindingDomain!
          g.assign (mkApp e m)
          return m.mvarId!
        let (_, g') ← g'.intro1
        let (h, g') ← g'.intro1
        thms ← g'.withContext (thms.add (.fvar h) #[] (mkFVar h))
        g := g'
  if any then
    return (g, some (← Simp.mkContext {} #[thms]))
  return (g, none)

/-- Try abstraction alone; rewriting (if applicable; furnish a pointwise
eta expansion so rewrite rules can match), with or without wrapper expansion
afterwards; expanding; expanding then rewriting. -/
private def solvePt (goal : Expr) (simpCtx? : Option Simp.Context) : MetaM Expr := do
  if let some pf ← ptAbs? goal then return pf
  if let some ctx := simpCtx? then
    let (r, _) ← simp (← etaGoal goal) ctx
    if r.expr.isAppOfArity ``Ptwise 3 then
      if let some pf ← ptAbs? r.expr then
        return ← r.mkEqMPR pf
      if let some pf ← ptAbs? (← ptExpand r.expr) then
        return ← r.mkEqMPR pf
  let goal' ← ptExpand goal
  if let some pf ← ptAbs? goal' then return pf
  if let some ctx := simpCtx? then
    let (r, _) ← simp goal' ctx
    if r.expr.isAppOfArity ``Ptwise 3 then
      if let some pf ← ptAbs? r.expr then
        return ← r.mkEqMPR pf
  throwError "could not show the map is pointwise (try unfolding wrappers){indentExpr goal}"
where
  etaGoal (goal : Expr) : MetaM Expr := do
    let #[X, _, f] := goal.getAppArgs | failure
    withLocalDeclD `x (seq X) fun x =>
    withLocalDecl `i .instImplicit (mkConst ``Cur) fun i => do
      return mkApp goal.appFn! (← mkLambdaFVars #[x, i] (mkApp2 f x i))

/-! ### Main recursion -/

private def satStep (rules : Rules) (g : MVarId) (goal : Expr) : MetaM (Array MVarId) := do
  let X := goal.appFn!.appArg!
  let e := headNorm (mkApp goal.appArg! (.bvar 0))
  -- If the predicate is simply constant, there's no need to decompose.
  if !e.hasLooseBVars then
    g.assign (mkApp2 (mkConst ``Sat.const goal.getAppFn.constLevels!) X e)
    return #[]
  let candidates := rules.getD (key e) #[]

  if let some gs ← tryRules g goal candidates then return gs
  return #[← fallback g goal]

private partial def solve (rules : Rules) (ctx : Option Simp.Context) (g : MVarId) :
    MetaM Unit := withIncRecDepth <| g.withContext do
  checkSystem "sati"
  if ← g.isAssigned then return
  let goal := headNorm (← instantiateMVars (← g.getType))
  trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.Tactic] "goal: {goal}"
  if goal.isAppOfArity ``Sat 2 then
    for g' in ← satStep rules g goal do
      solve rules ctx g'
  else if goal.isAppOfArity ``Ptwise 3 then
    g.assign (← solvePt goal ctx)
  else if goal.isForall then
    solve rules ctx (← g.intro1).2
  else
    unless ← withImplicit g.assumptionCore do
      throwError "could not discharge{indentExpr goal}"

/-- Prove a `Sat` goal by structural rules and local hypotheses.
Also works on `Ptwise` goals. -/
scoped elab "sati" : tactic =>
  Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
    unless ← isProp (← g.getType) do throwError "sati expects a proof goal"
    let rules ← collectRules
    let (g, ctx) ← setupPt g
    solve rules ctx g
    return []

end
end Sat.Tactic

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
