module
public import OAI.NumberTheory.EllipticRank.Brief.Rules

public meta section
namespace OAI.NumberTheory.RankCircuits.NSA.BriefMeta
open Lean Meta

/-- Shared caches: all solving in one context, only cache expressions
without pending solver-created metavariables. -/
structure State where
  cache : Std.HashMap Expr (Option Expr) := {}
  lower : Std.HashMap Expr (Array (Expr × Expr)) := {}

abbrev M := ReaderT Roster (StateRefT State MetaM)

/-- First try unifying arguments if heads syntactically match,
to avoid losing parameters erased after reduction. -/
def hintArgs (p t : Expr) : MetaM Unit := do
  let p := p.consumeMData
  let t := t.consumeMData
  if let some n := p.getAppFn.constName? then
    if t.isAppOfArity n p.getAppNumArgs then
      for a in p.getAppArgs, b in t.getAppArgs do discard <| isDefEq a b

def tryMatch (eqs : Array (Expr × Expr)) (ps : Array Expr)
    (bis : Array BinderInfo) : MetaM Bool := do
  for (a,b) in eqs do hintArgs a b
  let mut retry := #[]
  for (a,b) in eqs do
    unless ← isDefEq a b do retry := retry.push (a,b)
  for p in ps, bi in bis do
    if bi.isInstImplicit && !(← p.mvarId!.isAssigned) then
      let ty ← instantiateMVars (← inferType p)
      let .some inst ← trySynthInstance ty | return false
      unless ← isDefEq p inst do return false
  retry.allM (fun (a,b) => isDefEq a b)

abbrev freeze := LegalMeta.freeze

def edge? (b : Expr) (r : Expr ⊕ Name) : MetaM (Option (Expr × Expr)) :=
  withReducibleAndInstances do
    let f ← freshRule r
    let (ps,bis,t) ← forallMetaTelescope (← inferType f)
    let some (.edge a c) ← goal? t | return none
    unless ← tryMatch #[(c,b)] ps bis do return none
    observing? do return (← freeze a, ← freeze (mkAppN f ps))

def same (a b : Expr) : MetaM Bool := withReducibleAndInstances (isDefEq a b)

def lower (b : Expr) : M (Array (Expr × Expr)) := do
  if let some xs := (← get).lower[b]? then return xs
  let mut xs := #[(b,mkApp (mkConst ``Budget.refl) b)]
  -- Lower budgets by BFS. Fail on generating too many (e.g. infinite regress).
  for i in [:64] do
    let some (c,p) := xs[i]? | break
    for r in ← candidates (← read) (← keys c .edge) do
      if let some (a,q) ← edge? c r then
        unless ← xs.anyM (fun (d,_) => same a d) do
          if xs.size ≥ 64 then throwError "too many lower-budget edges at {b}"
          xs := xs.push (a,if i == 0 then q else
            mkApp5 (mkConst ``Budget.trans) a c b q p)
  trace[NSA.brief] "budgets up to {b}: {xs.map Prod.fst}"
  modify (fun s => {s with lower := s.lower.insert b xs})
  return xs

def le? (a b : Expr) : M (Option Expr) := do
  for (c,p) in ← lower b do if ← same a c then return some p
  return none

structure Plan where
  pf : Expr
  sides : Array MVarId

def assumption? (t : Expr) : M (Option Expr) := do
  for h in (← read).hints do if ← same t (← inferType h) then return some h
  for d in ← getLCtx do
    unless d.isImplementationDetail do if ← same t d.type then return some d.toExpr
  return none

def plan? (g : Value) (r : Expr ⊕ Name) (lower proof : Expr) : M (Option Plan) := do
  let f ← freshRule r
  let (ps,bis,t) ← forallMetaTelescope (← inferType f)
  let some (.value p) ← goal? t | return none
  unless ← withReducibleAndInstances (tryMatch #[(p.x,g.x),(p.a,g.a),(p.b,lower)] ps bis) do
    return none
  let mut sides := #[]
  for m in ps.map Expr.mvarId! do
    unless ← m.isAssigned do
      let some t ← liftM (observing? (m.getType >>= freeze)) | return none
      unless ← isProp t do return none
      match ← goal? t with
      | some (.value _) => sides := sides.push m
      | some (.edge a b) =>
        let some h ← le? a b | return none
        unless ← occursCheck m h do return none
        m.checkNotAssigned `brief
        m.assign h
      | none =>
        let some h ← assumption? t | return none
        unless ← occursCheck m h do return none
        m.checkNotAssigned `brief
        m.assign h
  trace[NSA.brief] "rule at {lower}: {f}"
  let mut pf := mkAppN f ps
  if g.b != lower then
    pf := mkApp6 (mkConst ``Brief.mono [g.u]) lower g.b g.a g.x proof pf
  return some {pf,sides}

def execute (solve : Value → M Expr) (p : Plan) : M Expr := do
  for m in p.sides do
    unless ← m.isAssigned do
      let some (.value g) ← goal? (← freeze (← m.getType)) |
        throwError "expected Brief side condition"
      let pf ← freeze (← solve g)
      unless ← occursCheck m pf do throwError "cyclic Brief side condition"
      m.checkNotAssigned `brief
      m.assign pf
  freeze p.pf

def tryRules (solve : Value → M Expr) (g : Value) : M (Option Expr) := do
  let ks := (← keys g.x .val) ++ (← keys g.a .obj)
  for r in ← candidates (← read) ks do
    for (b,p) in ← lower g.b do
      if let some plan ← plan? g r b p then
        return some (← execute solve plan)
  return none
