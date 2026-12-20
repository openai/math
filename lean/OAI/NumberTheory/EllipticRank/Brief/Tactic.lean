module
public import OAI.NumberTheory.EllipticRank.Brief.Match

public meta section
namespace OAI.NumberTheory.RankCircuits.NSA
open Lean Meta Elab Tactic
namespace BriefMeta

abbrev Solve := Value → M Expr

def solveEnv (solve : Solve) (b : Expr) (u : Level) (Γ e : Expr) : M Expr :=
  solve ⟨u, b, TransferMeta.fixedObj (mkApp (mkConst ``Option [u]) Γ) u, e⟩

def rebuild (solve : Solve) (g : Value) : M Expr := do
  -- opack-headed only. Transfer captures.
  let run : TransferMeta.ParseM _ := do
    return (← TransferMeta.parse .data g.a, ← TransferMeta.parse .data g.x)
  let ((a,x),st) ← run #[] {}
  if x.term.isFVar && st.captures.any (·.s == x.term) then
    throwError "no opack transfer:{indentExpr g.x}"
  let p ← TransferMeta.packFor st.captures #[x.term,a.term]
  TransferMeta.validate p.e
  let he ← solveEnv solve g.b p.u p.g p.e
  let h := mkAppN (TransferMeta.staged ``Brief.rebuild [g.u,p.u])
    #[g.b,g.a,g.x,p.g,p.e,he,p.abstract a.term,p.abstract x.term,p.s.seq,p.s.pf,x.pf]
  TransferMeta.close st.captures g.type h

/-- Try an internal_eq transfer rule. Use similar matching to Shadow. -/
def rewrite? (e : Expr) : MetaM (Option (Expr × Expr)) :=
  withReducibleAndInstances do
    let some key := e.getAppFn.constName? | return none
    let env ← getEnv
    let some rs := (TransferMeta.rewriteExt.getState env).find? key | return none
    for n in rs do
      if env.contains n then
        let f ← mkConstWithFreshMVarLevels n
        let (ps,bis,t) ← forallMetaTelescope (← inferType f)
        if let some (_,l,r) := t.eq? then
          if l.getAppNumArgs == e.getAppNumArgs then
            let eqs := #[(l.getAppFn,e.getAppFn)] ++ l.getAppArgs.zip e.getAppArgs
            if ← tryMatch eqs ps bis then
              if let some p ← observing? (freeze (mkAppN f ps)) then
                return some (← freeze r,p)
    return none

open Transfer.Prog in
def solveCore (solve : Solve) (g : Value) : M Expr := do
  if let some p ← tryRules solve g then return p
  if let some (x,p) ← rewrite? g.x then
    return mkApp6 (mkConst ``Brief.rewrite [g.u]) g.b g.a g.x x p (← solve {g with x})
  let weak ← TransferMeta.weak g.x
  if weak != g.x then return ← solve {g with x := weak}
  if let .const name us := g.x.getAppFn then
    let as := g.x.getAppArgs
    let rule n := mkAppN (mkApp (mkConst n us) g.b) as
    let env (Γ e) := solveEnv solve g.b us.head! Γ e
    match name, as with
    | ``empty, #[] => return rule ``brief_empty
    | ``GermKit.U.standard, #[_,_] => return rule ``Brief.standard₀
    | ``push, #[Γ,_,a,e,x] =>
      return mkApp2 (rule ``brief_push) (← env Γ e) (← solve ⟨us[1]!,g.b,a,x⟩)
    | ``assumeProof, #[Γ,_,_,e,_] =>
      return mkApp (rule ``brief_assumeProof) (← env Γ e)
    | ``Transfer.Prog.read, #[Γ,_,_,e,_,_] =>
      return mkApp (rule ``brief_read) (← env Γ e)
    | ``readType, #[Γ,_,e] =>
      return mkApp (rule ``brief_readType) (← env Γ e)
    | `OAI.NumberTheory.RankCircuits.NSA.opack, _ | `OAI.NumberTheory.RankCircuits.NSA.opackOn, _ =>
      return ← rebuild solve g
    | _, _ => pure ()
  if let some x ← TransferMeta.unfolded? g.x then return ← solve {g with x}
  throwError "no Brief rule:{indentExpr g.type}"

partial def solve (g : Value) : M Expr :=
  withIncRecDepth <| withTraceNode `NSA.brief (fun _ => return m!"{g.type}") do
    Core.checkSystem "brief"
    if let some opt := (← get).cache[g.type]? then
      let some pf := opt | throwError "cycle in brief rules:{indentExpr g.type}"
      return pf
    modify (fun s => {s with cache := s.cache.insert g.type none})
    let pf ← solveCore solve g
    modify (fun s => {s with cache := s.cache.insert g.type (some pf)})
    return pf

def prove (t : Expr) (hints : Array Expr := #[]) : MetaM Expr := withNewMCtxDepth do
  let go : M Expr := do
    if let some a ← arrow? t then
      let mut f := mkAppN (mkConst ``BriefArrow.mk a.getAppFn.constLevels!) a.getAppArgs
      for _ in [:3] do
        let some (.value g) ← goal? (← inferType f).bindingDomain! |
          throwError "expected Brief field"
        f := mkApp f (← solve g)
      return f
    match ← goal? t with
    | some (.value g) => solve g
    | some (.edge a b) =>
      let some pf ← le? a b | throwError "no budget edge:{indentExpr t}"
      return pf
    | none => throwError "expected Brief or ≤ on budgets:{indentExpr t}"
  let pf ← freeze (← (go (← roster hints)).run' {})
  TransferMeta.validate pf
  unless ← isDefEq (← inferType pf) t do throwError "type mismatch in brief"
  return pf

end BriefMeta

/-- Prove a goal `Brief b x` or `a ≤ b` on budgets.

* `brief`; `brief [terms, ...]` for additional hints (later ones prioritized).
* Committed-choice recursive application. If no rule matches, try an
  `internal_eq` transfer rewrite, WHNF (instances transparency including abbrevs),
  `★` primitives (recursive subgoals for Brief captures), opack/opackOn
  by transfer (only if transfers to standard lambda), unfolding
  `@[internal]`.
* Rules: hypotheses and hints first (also add type brief if no binders),
  then `@[brief]` rules, attribute priority. Ties prioritize value-indexed
  (by head before and after WHNF), then object-indexed (rule on bare bound
  variable; Obj must have fixed head). A rule `Brief b x` implicitly applies
  at any larger budget (auto-promoted). Tries at goal's budget first, then
  lower ones. Scalar side conditions: direct assumption (including hints).
  Budget edges: auto (below). Brief sides: recursive.
* Budget edges: also from hypotheses, hints and `@[brief]`. Discover lower
  budgets recursively by matching the upper budget. Edge rule must resolve
  fully after matching and instance synthesis. E.g.
  `@[brief] theorem ... : short ≤ long E`. Syntax of edge uses ≤ literally.
* `set_option trace.NSA.brief true` to diagnose.
* Also treats `BriefArrow` targets and hypotheses (not as rules
  or with extra binders), breaking into all three `Brief` fields.

Caveat: `★`/opack transfer can expand expressions for which brief assumptions
exist and require more basic brief inputs. E.g. `x : A ⟶ᵢ B` in a star term:
supply also Brief A, Brief B in case of type captures. And if `A` itself
expands, `transfer` can capture its data. Workaround: use generic lemma with
A kept variable; distinguish with non-internal wrappers (beware
transfer-type diamond); generalize to fresh variables rather than let aliases.
-/
scoped syntax (name := briefTac) &"brief" (" [" term,* "]")? : tactic

@[tactic briefTac] def evalBrief : Tactic := fun stx => withMainContext do
  let `(tactic| brief $[[$hints,*]]?) := stx | throwUnsupportedSyntax
  let hs ← match hints with
  | none => pure #[]
  | some ts => ts.getElems.mapM fun t => do
    let e ← instantiateMVars (← elabTermEnsuringType t none)
    if e.hasExprMVar then throwError "unresolved metavariables: {e}"
    return e
  liftMetaTactic fun g => g.withContext do
    let pf ← BriefMeta.prove (← instantiateMVars (← g.getType)) hs
    unless ← occursCheck g pf do throwError "cycle in brief result"
    g.checkNotAssigned `brief
    g.assign pf
    return []

end OAI.NumberTheory.RankCircuits.NSA
end

public section
namespace OAI.NumberTheory.RankCircuits.NSA

attribute [brief] Brief.idx Budget.brief_seed

@[brief] theorem brief_truthData (b : Budget) (p : Prop) : Brief b (truthData p) :=
  Brief.standard b _
