import OAI.CategoryTheory.DG.Grassmann.Basic

/-!
The tactics rewrite Grassmann point expressions and prove even linearity by composition.
-/

namespace OAI.CategoryTheory.DG.PointRewrite

open Lean Meta

abbrev Hints := Std.HashMap MVarId Expr

partial def head (e : Expr) : Expr :=
  let args := e.getAppArgs
  match e.getAppFn with
  | .lam _ _ body _ =>
    if let some val := args[0]? then head <| mkAppN (body.instantiate1 val) (args.extract 1)
    else e
  | .letE _ _ val body _ => head <| mkAppN (body.instantiate1 val) args
  | .mdata _ b => head <| mkAppN b args
  | _ => e

def sameHead (p e : Expr) : Bool :=
  let s := p.getAppFn
  let t := e.getAppFn
  (s == t || (s.isConst && t.isConst && s.constName! == t.constName!))

/-- On explicit paths, except indices, require same head. -/
def indexType (e : Expr) : MetaM Bool := do
  if e.hasLooseBVars then return false
  let t := head (← inferType e)
  match t.getAppFn.constName? with
  | some (.str _ s) =>
    return ["Prod","Unit","PUnit","Obj","Ob","objects","ObjTy","Index","Nat","Int","Bool",
      "Sum"].contains s
  | _ => return false

/-- Explicit-argument flags without reduction. -/
def explicitFlags (f : Expr) (n : Nat) : MetaM (Array Bool) := do
  if f.hasLooseBVars then return #[]
  let mut flags := #[]
  let mut t ← inferType f
  for _ in [:n] do
    match head t with
    | .forallE _ _ b bi =>
      t := b
      flags := flags.push bi.isExplicit
    | _ => break
  return flags

structure Acc where
  hints : Hints := {}
  visited : Std.HashSet (Expr × Expr × Bool) := {}
  failed : Bool := false

abbrev M := StateT Acc MetaM

private def hint (m : MVarId) (val : Expr) : M Unit := do
  if !(← get).hints.contains m then
    modify fun s => {s with hints := s.hints.insert m val}

partial def gather (strict : Bool) (p e : Expr) (tys : Array Expr) : M Unit := do
  if (← get).failed || p == e || (!strict && !p.hasExprMVar) then return
  let p := head p
  let e := head e
  if tys.isEmpty then
    if (← get).visited.contains (p,e,strict) then return
    modify fun s => {s with visited := s.visited.insert (p,e,strict)}
  if let .mvar m := p then
    if !e.hasLooseBVars then hint m e
    return
  if let .mvar m := p.getAppFn then
    let vs := (Array.range tys.size).reverse.map mkBVar
    if p.getAppArgs.map Expr.consumeMData == vs then
      hint m (tys.foldr (fun t b => mkLambda `x .default t b) e)
    return

  if p.isLambda || e.isLambda then
    if let (.lam _ pt pb _, .lam _ et eb _) := (p,e) then
      gather false pt et tys
      gather strict pb eb (tys.push et)
    return
  if sameHead p e && p.getAppNumArgs == e.getAppNumArgs then
    let n := p.getAppNumArgs
    let flags ← if strict then explicitFlags p.getAppFn n else pure #[]
    let pairs := p.getAppArgs.zip e.getAppArgs
    for (rp,i) in pairs.zipIdx do
      gather (strict && flags[i]?.getD true) rp.1 rp.2 tys
  else if strict && !(← indexType p) && !(← indexType e) then
    modify fun s => {s with failed := true}

def agrees (params : Array Expr) (p e : Expr) : MetaM Bool := do
  let (_,s) ← (gather true p e #[]).run {}
  if s.failed then return false
  for param in params do
    if let .mvar m := param then
      if !(← m.isAssigned) then
        if let some val := s.hints[m]? then
          let _ ← isDefEq param val
  isDefEq p e

end OAI.CategoryTheory.DG.PointRewrite

namespace OAI.CategoryTheory.DG.PointRewrite

open Lean Meta Elab Lean.Elab.Tactic

structure Rule where
  key : Expr
  ref : FVarId ⊕ Name
  rev : Bool
  pre : Bool

def eqSides (t : Expr) (rev := false) : MetaM (Expr × Expr) :=
  if let some (_,a,b) := (head t).eq? then pure (if rev then (b,a) else (a,b))
  else throwError "Expected equality: {t}"

declare_syntax_cat pointRwArg
syntax ("↓ ")? ("← ")? ident : pointRwArg

def elabRule (stx : TSyntax `pointRwArg) : TacticM Rule := do
  let `(pointRwArg| $[↓%$pre]? $[←%$rev]? $id:ident) := stx
    | throwError "Invalid rule"
  let some e ← Term.resolveId? id (withInfo := true)
    | throwError "Could not resolve: {id}"
  let ref ←
    if let some name := e.constName? then pure (.inr name)
    else if let .fvar f := e then pure (.inl f)
    else throwError "Expected theorem name or local hypothesis"
  let key ← forallTelescope (← inferType e) fun _ t => do
    let (a,_) ← eqSides t rev.isSome
    return (head a).getAppFn
  return { key, ref, rev := rev.isSome, pre := pre.isSome }

def step? (rules : Array Rule) (pre : Bool) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  for r in rules do
    if pre == r.pre && sameHead e r.key then
      let res ← withNewMCtxDepth do
        let f ← match r.ref with
          | .inl id => pure (.fvar id)
          | .inr n => mkConstWithFreshMVarLevels n
        let (xs,_,t) ← forallMetaTelescope (← inferType f)
        let (p,q) ← eqSides t r.rev
        if ← agrees xs p e then
          let pf ← instantiateMVars (mkAppN f xs)
          if !pf.hasExprMVar then
            let q ← instantiateMVars q
            if head q != e then
              return some (q, ← if r.rev then mkEqSymm pf else pure pf)
        return none
      if res.isSome then return res
  return none

def trans (p q : Option Expr) : MetaM (Option Expr) :=
  match p,q with
  | none,a => pure a
  | a,none => pure a
  | some p, some q => return some (← mkEqTrans p q)

partial def norm (rules : Array Rule) (e : Expr) : MetaM (Expr × Option Expr) :=
  withIncRecDepth do
  Lean.Core.checkSystem "point_rw"
  let e := head e
  if let some (e',p) ← step? rules true e then
    let (e'',q) ← norm rules e'
    return (e'', ← trans (some p) q)
  let mut f := e.getAppFn
  let mut ty ← inferType f
  let mut pf : Option Expr := none
  for x in e.getAppArgs do
    let .forallE _ _ ty' bi ← whnf ty
      | throwError "Not a function: {f}"
    if let some p := pf then
      pf := some (← mkCongrFun p x)
    if bi.isExplicit && !ty'.hasLooseBVars then
      let (x',q) ← norm rules x
      if let some q := q then
        pf ← trans pf (some (← mkCongrArg f q))
      f := mkApp f x'
      ty := ty'
    else
      f := mkApp f x
      ty := ty'.instantiate1 x
  if let some (e',q) ← step? rules false f then
    let (e'',p) ← norm rules e'
    return (e'', ← trans (← trans pf (some q)) p)
  return (f,pf)

def point (x : Expr) := mkApp (mkConst ``Grassmann) x
def lam (x body : Expr) := mkLambda `p .default (point x) body

def evenLinear? (t : Expr) : Option (Expr × Expr × Expr) := do
  let t := head t
  guard (t.isAppOfArity ``EvenLinear 3)
  let #[x,y,f] := t.getAppArgs | none
  return (x,y,head (mkApp f (mkBVar 0)))

def split? (body : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let args := body.getAppArgs
  let #[(arg,i)] := args.zipIdx.filter fun (a,_) => a.hasLooseBVars | return none
  let f := body.getAppFn
  if f.hasLooseBVars || (head arg).isBVar then return none
  let ty ← inferType (mkAppN f (args.extract 0 i))
  let .forallE _ d b _ ← whnf ty | return none
  if b.hasLooseBVars then return none

  let some y ← expose d 8 | return none
  return some (y,mkAppN f (args.set! i (mkBVar 0)),arg)
where
  expose (d : Expr) : Nat → MetaM (Option Expr)
  | 0 => return none
  | n+1 => do
    let d := head d
    if d.isAppOfArity ``Grassmann 1 then return some d.appArg!
    let some d' ← unfoldDefinition? d | return none
    expose d' n

def detectLocals : MetaM (Array Expr) := do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let mut t ← instantiateMVars d.type
    while (head t).isForall do t := (head t).bindingBody!
    if (head t).isAppOf ``EvenLinear then out := out.push d.toExpr
  return out

partial def proveEvenLinear (locals : Array Expr) (x z body : Expr) : MetaM Expr :=
  withIncRecDepth do
  Lean.Core.checkSystem "point_rw"
  let body := head body
  if body == mkBVar 0 && (← isDefEq x z) then return mkApp (mkConst ``EvenLinear.id) x

  for f in locals do
    if let some p ← direct x z body f then return p

  if let some (y,fa,ga) ← split? body then
    let hf ← proveEvenLinear locals y z fa
    let hg ← proveEvenLinear locals x y ga
    return mkAppN (mkConst ``EvenLinear.comp) #[x,y,z,lam y fa,lam x ga,hf,hg]

  if let some n := body.getAppFn.constName? then
    for th in (← Mathlib.Meta.FunProp.getTheoremsForFunction n ``EvenLinear) do
      if let some p ← direct x z body (← th.getProof) then return p
  throwError "Could not prove Softness of {lam x body}"
where
  direct (x z body f : Expr) : MetaM (Option Expr) := do
    let (xs,_,t) ← forallMetaTelescope (← inferType f)
    let some (a,b,pat) := evenLinear? t | return none
    if !sameHead body pat then return none
    if !(← agrees xs (lam a pat) (lam x body)) then return none
    if !(← isDefEq a x) || !(← isDefEq b z) then return none
    for v in xs do
      if let .mvar m ← instantiateMVars v then
        let ty ← instantiateMVars (← m.getType)
        if ty.hasExprMVar then return none
        let some (a,b,c) := evenLinear? ty | return none
        let p ← proveEvenLinear locals a b c
        if !(← isDefEq (.mvar m) p) then return none
    let p ← instantiateMVars (mkAppN f xs)
    return if p.hasExprMVar then none else some p

def run (goal : MVarId) (rules : Array Rule) (partialEq : Bool) :
    MetaM (List MVarId) := do
  let (_,goal) ← goal.intros
  goal.withContext do
  let t ← instantiateMVars (← goal.getType)
  if let some (x,y,b) := evenLinear? t then
    let pf ← withNewMCtxDepth do proveEvenLinear (← detectLocals) x y b
    goal.assignIfDefEq pf
    return []
  let (lhs,rhs) ← eqSides t
  let (a,p) ← norm rules lhs
  let (b,q) ← norm rules rhs
  let (mid,rest) ← if partialEq then do
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
    pure (m,[m.mvarId!])
  else do
    unless ← isDefEq a b do
      throwError "Silk normalization left sides unequal:{indentExpr a}{indentExpr b}"
    pure (← mkEqRefl a,[])
  let pf ← trans p (some mid)
  let some pf ← trans pf (← q.mapM mkEqSymm) | throwError "No proof?"
  goal.assignIfDefEq pf
  return rest

def call (args : Option (Syntax.TSepArray `pointRwArg ",")) (partialEq : Bool) : TacticM Unit :=
  withMainContext do
    let rules ← (args.map (·.getElems) |>.getD #[]).mapM elabRule
    liftMetaTactic fun g => run g rules partialEq

syntax &"point_rw" (" [" pointRwArg,* "]")? : tactic
elab_rules : tactic
  | `(tactic| point_rw $[[$args,*]]?) => call args false

syntax &"point_rw_nf" (" [" pointRwArg,* "]")? : tactic
elab_rules : tactic
  | `(tactic| point_rw_nf $[[$args,*]]?) => call args true

end OAI.CategoryTheory.DG.PointRewrite

namespace OAI.CategoryTheory.DG.PointRewrite.Spine

open Lean Meta Elab Lean.Elab.Tactic

partial def firstHints (p e : Expr) : StateT Hints MetaM Unit :=
  do
    Lean.Core.checkSystem "point_spine_rw"
    if !p.hasExprMVar then return
    let p := head p
    let e := head e
    if p.isLambda && e.isLambda then
      firstHints p.bindingBody! e.bindingBody!
    else if sameHead p e && p.getAppNumArgs == e.getAppNumArgs then
      let flags ← explicitFlags p.getAppFn p.getAppNumArgs
      let pairs := p.getAppArgs.zip e.getAppArgs
      for (pair,i) in pairs.zipIdx do
        if let .mvar m := head pair.1 then
          if !pair.2.hasLooseBVars then modify fun s => s.insert m pair.2
        else if flags[i]?.getD true then firstHints pair.1 pair.2

def matchesSpine (params : Array Expr) (p e : Expr) : MetaM Bool := do
  let (_,hints) ← (firstHints p e).run {}
  let (_,s) ← (gather true p e #[]).run { hints }
  if s.failed then return false
  for param in params do
    if let .mvar m := param then
      if !(← m.isAssigned) then
        if let some val := s.hints[m]? then
          let _ ← isDefEq param val
  isDefEq p e

def step? (rules : Array Rule) (pre : Bool) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  for r in rules do
    if pre == r.pre && sameHead e r.key then
      let res ← withNewMCtxDepth do
        let f ← match r.ref with
          | .inl id => pure (.fvar id)
          | .inr n => mkConstWithFreshMVarLevels n
        let (xs,_,t) ← forallMetaTelescope (← inferType f)
        let (p,q) ← eqSides t r.rev
        if ← matchesSpine xs p e then
          let pf ← instantiateMVars (mkAppN f xs)
          if !pf.hasExprMVar then
            let q ← instantiateMVars q
            if head q != e then
              return some (q, ← if r.rev then mkEqSymm pf else pure pf)
        return none
      if res.isSome then return res
  return none

def congr (α β f x y h : Expr) : MetaM Expr :=
  return mkApp6 (mkConst ``congrArg [← getLevel α, ← getLevel β]) α β x y f h

partial def norm (rules : Array Rule) (e : Expr) : MetaM (Expr × Option Expr) :=
  withIncRecDepth do
  Lean.Core.checkSystem "point_rw"
  let e := head e
  if let some (e',p) ← Spine.step? rules true e then
    let (e'',q) ← Spine.norm rules e'
    return (e'', ← trans (some p) q)
  let mut f := e.getAppFn
  let mut ty ← inferType f
  let mut pf : Option Expr := none
  for x in e.getAppArgs do
    let .forallE _ dom ty' bi ← whnf ty
      | throwError "Not a function: {f}"
    if let some p := pf then
      pf := some (← mkCongrFun p x)
    let ty' := head ty'
    if bi.isExplicit && !ty'.hasLooseBVars then
      let (x',q) ← Spine.norm rules x
      if let some q := q then
        pf ← trans pf (some (← congr dom ty' f x x' q))
      f := mkApp f x'
      ty := ty'
    else
      f := mkApp f x
      ty := ty'.instantiate1 x
  if let some (e',q) ← Spine.step? rules false f then
    let (e'',p) ← Spine.norm rules e'
    return (e'', ← trans (← trans pf (some q)) p)
  return (f,pf)

partial def proveEvenLinear (locals : Array Expr) (x z body : Expr) : MetaM Expr :=
  withIncRecDepth do
  Lean.Core.checkSystem "point_rw"
  let body := head body
  if body == mkBVar 0 && (← isDefEq x z) then return mkApp (mkConst ``EvenLinear.id) x

  for f in locals do
    if let some p ← direct x z body f then return p

  if let some (y,fa,ga) ← split? body then
    let hf ← Spine.proveEvenLinear locals y z fa
    let hg ← Spine.proveEvenLinear locals x y ga
    return mkAppN (mkConst ``EvenLinear.comp) #[x,y,z,lam y fa,lam x ga,hf,hg]

  if let some n := body.getAppFn.constName? then
    for th in (← Mathlib.Meta.FunProp.getTheoremsForFunction n ``EvenLinear) do
      if let some p ← direct x z body (← th.getProof) then return p
  throwError "Could not prove Softness of {lam x body}"
where
  direct (x z body f : Expr) : MetaM (Option Expr) := do
    let (xs,_,t) ← forallMetaTelescope (← inferType f)
    let some (a,b,pat) := evenLinear? t | return none
    if !sameHead body pat then return none
    if !(← matchesSpine xs (lam a pat) (lam x body)) then return none
    if !(← isDefEq a x) || !(← isDefEq b z) then return none
    for v in xs do
      if let .mvar m ← instantiateMVars v then
        let ty ← instantiateMVars (← m.getType)
        if ty.hasExprMVar then return none
        let some (a,b,c) := evenLinear? ty | return none
        let p ← Spine.proveEvenLinear locals a b c
        if !(← isDefEq (.mvar m) p) then return none
    let p ← instantiateMVars (mkAppN f xs)
    return if p.hasExprMVar then none else some p

def run (goal : MVarId) (rules : Array Rule) (partialEq : Bool) :
    MetaM (List MVarId) := do
  let (_,goal) ← goal.intros
  goal.withContext do
  let t ← instantiateMVars (← goal.getType)
  if let some (x,y,b) := evenLinear? t then
    let pf ← withNewMCtxDepth do Spine.proveEvenLinear (← detectLocals) x y b
    goal.assignIfDefEq pf
    return []
  let (lhs,rhs) ← eqSides t
  let (a,p) ← Spine.norm rules lhs
  let (b,q) ← Spine.norm rules rhs
  let (mid,rest) ← if partialEq then do
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
    pure (m,[m.mvarId!])
  else do
    unless ← isDefEq a b do
      throwError "Silk normalization left sides unequal:{indentExpr a}{indentExpr b}"
    pure (← mkEqRefl a,[])
  let pf ← trans p (some mid)
  let some pf ← trans pf (← q.mapM mkEqSymm) | throwError "No proof?"
  goal.assignIfDefEq pf
  return rest

def call (args : Option (Syntax.TSepArray `pointRwArg ",")) (partialEq : Bool) : TacticM Unit :=
  withMainContext do
    let rules ← (args.map (·.getElems) |>.getD #[]).mapM elabRule
    liftMetaTactic fun g => Spine.run g rules partialEq

syntax &"point_spine_rw" (" [" pointRwArg,* "]")? : tactic
elab_rules : tactic
  | `(tactic| point_spine_rw $[[$args,*]]?) => Spine.call args false

syntax &"point_spine_rw_nf" (" [" pointRwArg,* "]")? : tactic
elab_rules : tactic
  | `(tactic| point_spine_rw_nf $[[$args,*]]?) => Spine.call args true

end OAI.CategoryTheory.DG.PointRewrite.Spine
