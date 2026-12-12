module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Syntax

/-!
# Display

Approximate notation, not for re-parsing.

Where convenient we print the native meaning as a lambda body with arguments
labelled by the values passed in. Thus `☆[x,y | x+y]` is what you would get with
`☆(x+y)`, argument order x,y. This reveals some details of which symbol;
as usual in Lean, terms that look the same can still differ (e.g. λ-binder types,
or the semantic sort used for the result value).
-/

public meta section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Pretty

open Lean Meta PrettyPrinter Delaborator SubExpr
open Reify

-- Output only.
scoped syntax:max "☆[" term,* " | " term "]" : term
scoped syntax:max "★[" term,* " | " term "]" : term
scoped syntax:max "☆[" term,* " |ₜ " term "]" : term
scoped syntax:max "★[" term,* " |ₜ " term "]" : term
scoped syntax:max "⦗" ident " := " term "⦘" : term

structure Arg where
  stx : Term
  isVar : Bool

def getArg : DelabM Arg := do
    let stx ← delab
    let lctx ← getLCtx
    let e ← getExpr
    return { stx, isVar := stx.raw.isIdent &&
      (lctx.findFromUserName? stx.raw.getId).any (·.toExpr == e) }

/-- Flatten the tuple passed to an internal symbol, retaining
subexpression positions. -/
def getArgs : DelabM (List Arg) := do
  if (← getExpr) == uu then return []
  let mut args := #[]
  let mut e := (← read).subExpr
  for _ in [0:128] do
    unless (unpair? e.expr).isSome do break
    let (a,tail) ← withReader (fun c => { c with subExpr := e }) do
      return (← withAppFn (withAppArg getArg), ← withAppArg (return (← read).subExpr))
    args := args.push a
    e := tail
  let a ← withReader (fun c => { c with subExpr := e }) getArg
  return (args.push a).toList

structure View where
  args : Array Term
  body : Term

def render (isTy : Bool) (v : View) : Delab := do
  if v.args.isEmpty then
    if isTy then `(★ $(v.body))
    else `(☆ $(v.body))
  else
    if isTy then `(★[$(v.args),* | $(v.body)])
    else `(☆[$(v.args),* | $(v.body)])

/-- Show the body, unfolding tuple projections to argument names.
The function has syntax `fun tuple => ...`, and the tuple domain is
a sigma telescope when there is more than one argument.
We print inside the body at its subexpression position. -/
def trySplit (args : List Arg) : DelabM View := do
  let .lam _ t b _ ← getExpr | failure
  if args.isEmpty then
    guard !b.hasLooseBVars
    return ⟨#[], ← descend b 1 delab⟩

  let lctx ← getLCtx
  let f ← getExpr
  let captured : NameSet := (collectFVars {} f).fvarIds.foldl (fun set i =>
    if let some d := lctx.find? i then set.insert d.userName else set) {}
  let mut ctx := lctx
  let mut argsOut : Array Term := #[]
  let mut xs := #[]
  let mut rest := t
  let mut used := captured
  let len := args.length
  for a in args do
    let (name,stx) ←
      if a.isVar && a.stx.raw.isIdent && !used.contains a.stx.raw.getId then
        pure (a.stx.raw.getId, a.stx)
      else do
        let name := ctx.getUnusedName `ξ
        pure (name, ← `(⦗$(mkIdent name) := $(a.stx)⦘))
    used := used.insert name
    let i ← mkFreshFVarId
    let x := mkFVar i
    let (type,tail) ←
      if xs.size+1 == len then pure (rest,rest)
      else do
        guard (rest.isAppOfArity ``Sigma 2 && rest.appArg!.isLambda)
        pure (rest.appFn!.appArg!,rest.appArg!.bindingBody!.instantiate1 x)
    rest := tail
    ctx := ctx.mkLocalDecl i name type
    argsOut := argsOut.push stx
    xs := xs.push x
  let z := Expr.fvar (← mkFreshFVarId)
  let body ←
    if let #[x] := xs then pure (b.instantiate1 x)
    else do
      let body := (b.instantiate1 z).replace fun e =>
        if !e.hasFVar then some e else (leaf? z xs.size e).bind (xs[·]?)
      guard !(body.hasAnyFVar (· == z.fvarId!))
      pure body
  return ⟨argsOut, ← withLCtx' ctx <| descend body 1 delab⟩

/-- Fallback: with a tuple function. -/
def full (isTy : Bool) (args : Array Term) : Delab := do
  let f ← delab
  if isTy then `(★[$args,* |ₜ $f])
  else `(☆[$args,* |ₜ $f])

def call (isTy : Bool) (nativeIdx : Nat) : Delab := do
  let args ← withAppArg getArgs
  let split? ← withNaryArg nativeIdx (some <$> trySplit args <|> pure none)
  match split? with
  | some v => render isTy v
  | none => withNaryArg nativeIdx <| full isTy (args.toArray.map (·.stx))

def enable : Delab → Delab :=
  whenNotPPOption getPPExplicit ∘ whenPPOption getPPNotation

@[app_delab Core.Box.T]
def showType : Delab := enable do
  guard ((← getExpr).getAppNumArgs == 2)
  let b := (← getExpr).appArg!
  if b.isAppOfArity ``Core.simple 3 then
    let α ← withAppArg (withNaryArg 1 delab)
    `(★ $α)
  else do
    guard (b.isAppOfArity ``Core.sort 5)
    withAppArg <| call true 2

@[app_delab Core.predicate]
def showPred : Delab := enable do
  guard ((← getExpr).getAppNumArgs == 4)
  call false 2

@[app_delab Core.operation]
def showOperation : Delab := enable do
  guard ((← getExpr).getAppNumArgs == 6)
  call false 3

@[app_delab Core.function]
def showFunction : Delab := enable do
  guard ((← getExpr).getAppNumArgs == 7)
  call false 4

@[app_delab ascribed]
def showAscribed : Delab := enable do
  guard ((← getExpr).getAppNumArgs == 2)
  withAppArg delab

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Pretty
