module

public import OAI.Geometry.Langlands.EF.DSLClosure
public meta import Lean.Elab.Tactic

/-! # Syntax-directed trivalent volume calculus -/

public section

namespace OAI.Geometry.Langlands.EF.VolumeTac

section helpers
variable {σ : Type} {O : Slots σ} {α : Type} [Bits α] {n : ℕ}

theorem id' (O : Slots σ) (A : Type) [Bits A] (_ : Unit) : TC' O 0 (fun _ (x : A) => x) :=
  .rewire .id

theorem const (O : Slots σ) (B : Type) [Bits B] (x : α) :
    TC' O 0 (fun _ (_ : B) => x) := .rewire (.const _)

theorem proj {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Bits (A i)]
    {f : σ → α → ∀ i, A i} (h : TC' O n f) (i : ι) :
    TC' O n (fun s x => f s x i) :=
  ((TC'.rewire (.eval i)).comp h).mono (by omega)

theorem pi {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Bits (A i)]
    {f : ∀ i, σ → α → A i} {c : ι → ℕ} (h : ∀ i, TC' O (c i) (f i)) :
    TC' O (∑ᶠ i, c i) (fun s x i => f i s x) :=
  .pi h
end helpers

meta section

open Lean Meta Elab Tactic

inductive Kind | tv | tc
  deriving Inhabited, BEq

structure Ctx where
  σ : Expr
  O : Expr
  α : Expr
  deriving Inhabited

def Ctx.funOf (c : Ctx) (body : Expr) : Expr :=
  mkLambda `s .default c.σ <| mkLambda `x .default c.α body

structure Goal where
  ctx : Ctx
  k : Kind
  cost : Expr
  body : Expr -- with two loose variables
  lift : Bool
  deriving Inhabited

partial def betaHead (e : Expr) : Expr :=
  let u := e.consumeMData
  if u.isHeadBetaTarget then betaHead u.headBeta else u

def parseGoal (type : Expr) : MetaM Goal := do
  let type := betaHead type
  let f := type.getAppFn.constName?.getD .anonymous
  let tv := f == ``TV || f == ``TV'
  unless tv || f == ``TC || f == ``TC' do
    throwError "expected TV/TV'/TC/TC', got{indentExpr type}"
  let args := type.getAppArgs
  let plain := f == ``TV || f == ``TC
  let σ := if plain then mkConst ``Unit else args[args.size - 4]!
  let O := if plain then mkConst ``Slots.none else args[args.size - 3]!
  let body := args.back!.beta (if plain then #[.bvar 0] else #[.bvar 1, .bvar 0])
  return ⟨⟨σ, O, args[0]!⟩, if tv then .tv else .tc, args[args.size - 2]!, body, plain⟩

initialize rules : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (head, decl) => m.insert head (decl :: m.getD head [])
  }

initialize registerTraceClass `OAI.Geometry.Langlands.EF.VolumeTac

/-- A public lemma about TV, TV', TC or TC', matched in composition by `tvolume`. -/
initialize registerBuiltinAttribute {
  name := `tv_rule
  descr := "rule for tvolume"
  add := fun decl _ k => MetaM.run' do
    let head ← forallTelescope (← getConstInfo decl).type fun _ type => do
      let goal ← parseGoal type
      let some head := goal.body.getAppFn.constName?
        | throwError "expected a head symbol"
      return head
    rules.add (head, decl) k
}

def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) a b x y
def fst (a b x : Expr) : Expr := mkApp3 (mkConst ``Prod.fst [.zero, .zero]) a b x
def snd (a b x : Expr) : Expr := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) a b x
def prod (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) a b

-- Find explicit paths q.2.1 etc in a rule's body.
def atPath (q : Expr) : List Bool → Expr → Bool
  | [], e => e.consumeMData == q
  | i :: is, e =>
      let e := e.consumeMData
      e.isAppOfArity (if i then ``Prod.snd else ``Prod.fst) 3 &&
        atPath q is e.appArg!

partial def holes (ctx : Ctx) (q body : Expr) (α : Expr) (path : List Bool) : MetaM Expr := do
  -- If both projections used, split the argument as two holes.
  let both := [false, true].all fun i => (body.find? (atPath q (i :: path))).isSome
  if both then
    let type ← whnf α
    let some (a, b) := type.prod? | failure
    return pair a b (← holes ctx q body a (false :: path)) (← holes ctx q body b (true :: path))
  let m ← mkFreshExprMVar (← mkArrow ctx.σ (← mkArrow ctx.α α))
  return mkApp2 m (.bvar 1) (.bvar 0)

def project? (e : Expr) : Option Expr := do
  let fst := e.isAppOfArity ``Prod.fst 3
  guard (fst || e.isAppOfArity ``Prod.snd 3)
  let pair := e.appArg!.consumeMData
  guard (pair.isAppOfArity ``Prod.mk 4)
  return if fst then pair.appFn!.appArg! else pair.appArg!

partial def contractPairs (e : Expr) : Expr :=
  let f := e.replace project?
  if f == e then e else contractPairs f

/-- Try a rule. Returns relative proof with (optionally) an inner function to compose. -/
def applyRule (ctx : Ctx) (k : Kind) (body : Expr) (rule : Expr) :
    MetaM (Expr × Option Expr) := do
  let (ms, bi, type) ← forallMetaTelescope (betaHead (← instantiateMVars (← inferType rule)))
  let goal ← parseGoal type
  unless goal.k == k do failure
  unless goal.lift do
    unless ← isDefEq ctx.σ goal.ctx.σ do failure
    unless ← isDefEq ctx.O goal.ctx.O do failure
  let goalBody := ctx.funOf body
  let q := Expr.fvar (← mkFreshFVarId)
  let arg ← do
    let unfolded := goal.body.instantiate1 q
    if unfolded.hasAnyFVar (· == q.fvarId!) then
      pure (← holes ctx q unfolded goal.ctx.α [])
    else
      -- Constant rule; domain must unify directly
      unless ← isDefEq ctx.α goal.ctx.α do failure
      pure (Expr.bvar 0)
  let mapped := ctx.funOf (contractPairs (goal.body.instantiate #[arg, .bvar 1]))
  unless ← isDefEq (← inferType mapped) (← inferType goalBody) do failure
  unless ← isDefEq mapped goalBody do failure
  for m in ms, b in bi do
    if b.isInstImplicit && !(← m.mvarId!.isAssigned) then
      let i ← synthInstance (← inferType m)
      unless ← isDefEq m i do failure
  let pf ← instantiateMVars (mkAppN rule ms)
  let f ← instantiateMVars (ctx.funOf arg)
  if pf.hasMVar || f.hasMVar then throwError "unsolved metavariables"
  let pf ← if goal.lift then
    mkAppM (if k == .tc then ``TC'.lift else ``TV'.lift) #[ctx.O, pf]
  else pure pf
  let arg := f.bindingBody!.bindingBody!.headBeta
  if arg.isBVar && arg.bvarIdx! == 0 then return (pf, none)
  if k == .tc && arg == body then failure
  return (pf, some arg)

def tryRule (ctx : Ctx) (k : Kind) (body : Expr) (rule : Expr) :
    MetaM (Option (Expr × Option Expr)) :=
  do
    let st ← saveState
    try
      return some (← withReducibleAndInstances (applyRule ctx k body rule))
    catch e =>
      st.restore
      trace[OAI.Geometry.Langlands.EF.VolumeTac] "failed rule {rule}: {e.toMessageData}"
      return none

def findRule (locals : Array Expr) (ctx : Ctx) (k : Kind) (body : Expr) :
    MetaM (Option (Expr × Option Expr)) := do
  for l in locals do
    if let some r ← tryRule ctx k body l then return some r
  if let some head := body.getAppFn.constName? then
    for n in (rules.getState (← getEnv)).getD head [] do
      if let some r ← tryRule ctx k body (← mkConstWithFreshMVarLevels n) then
        return some r
  return none

def compName : Kind → Name
  | .tc => ``TC'.comp
  | .tv => ``TV'.comp

partial def go (locals : Array Expr) (ctx : Ctx) (k : Kind) (body : Expr) :
    MetaM Expr := withIncRecDepth do
  let recu := go locals ctx k
  let body := body.headBeta.consumeMData
  if let .proj name i src := body.getAppFn then
    if name == ``Prod then
      let srcT ← inferType (ctx.funOf src)
      unless !srcT.bindingBody!.bindingBody!.hasLooseBVars do
        throwError "dependent projection"
      let some (a, b) := (← whnf srcT.bindingBody!.bindingBody!).prod? | failure
      unless ← isDefEq (← inferType a) (.sort .one) do throwError "expected small type"
      unless ← isDefEq (← inferType b) (.sort .one) do throwError "expected small type"
      let newFn := (if i == 0 then fst else snd) a b src
      return ← recu (mkAppN newFn body.getAppArgs)
  if body.isHeadBetaTarget then return ← recu body
  trace[OAI.Geometry.Langlands.EF.VolumeTac] "seeking volume of {ctx.funOf body}"
  if k == .tc then
    if !body.hasLooseBVars then
      return ← mkAppM ``const #[ctx.O, ctx.α, body]
    if body == .bvar 0 then
      return ← mkAppM ``id' #[ctx.O, ctx.α, mkConst ``Unit.unit]
  if let .letE _ ty val b _ := body then
    if ty.hasLooseBVars then throwError "dependent let"
    let g ← go locals ctx .tc val
    let newBody := b.instantiate #[snd ctx.α ty (.bvar 0), fst ctx.α ty (.bvar 0), .bvar 1]
    let newCtx := {ctx with α := prod ctx.α ty}
    -- For let, the body could have actually used the value when elaborating.
    check (newCtx.funOf newBody)
    let h ← go locals newCtx k newBody
    return ← mkAppM (compName k) #[h, ← mkAppM ``TC'.pairId #[g]]
  if k == .tc && body.isAppOfArity ``Prod.mk 4 then
    let h ← recu body.appFn!.appArg!
    return ← mkAppM ``TC'.pair #[h, ← recu body.appArg!]
  if k == .tv then
    if body.isAppOfArity ``HMul.hMul 6 then
      let h ← recu body.appFn!.appArg!
      return ← mkAppM ``TV'.mul #[h, ← recu body.appArg!]
    if body.isAppOfArity ``finsum 4 then
      let ty := body.getAppArgs[1]!
      if ty.hasLooseBVars then throwError "dependent finsum"
      unless ← isDefEq (← inferType ty) (.sort .one) do throwError "expected small type"
      let t := body.appArg!.instantiate #[fst ctx.α ty (.bvar 0), .bvar 1]
      let h ← go locals {ctx with α := prod ctx.α ty} .tv (mkApp t (snd ctx.α ty (.bvar 0)))
      return ← mkAppM ``TV'.trace #[h]
    if body.isAppOfArity ``finprod 4 then
      let ty := body.getAppArgs[1]!
      if ty.hasLooseBVars then throwError "dependent finprod"
      let hs ← withLocalDeclD `i ty fun i => do
        let h ← recu (mkApp body.appArg! i)
        mkLambdaFVars #[i] h
      return ← mkAppM ``TV'.finprod #[hs]
  if let some (pf, arg) ← findRule locals ctx k body then
    if let some b := arg then
      return ← mkAppM (compName k) #[pf, ← go locals ctx .tc b]
    return pf
  if k == .tc then
    if let .lam x ty b _ := body then
      if ty.hasLooseBVars then throwError "dependent lambda"
      let hs ← withLocalDeclD x ty fun i => do
        let h ← recu (b.instantiate1 i)
        mkLambdaFVars #[i] h
      return ← mkAppM ``pi #[hs]
    if let .app f i := body then
      if !i.hasLooseBVars then
        return ← mkAppM ``proj #[← recu f, i]
  throwError "no trivalent-volume rule for{indentExpr (ctx.funOf body)}"

def solve (m : MVarId) (locals : Array Expr) : MetaM MVarId := do
  let target ← instantiateMVars (← m.getType)
  let g ← parseGoal target
  if target.hasMVar then
    throwError "unsolved metavariables in tvolume goal"
  let h ← go locals g.ctx g.k g.body
  let actual ← parseGoal (← inferType h)
  let le ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[actual.cost, g.cost])
  let pf ← mkAppM (if g.k == .tv then ``TV'.mono else ``TC'.mono) #[h, le]
  unless ← isDefEq target (← inferType pf) do
    throwError "volume derivation has wrong type"
  unless ← m.checkedAssign pf do throwError "generated proof doesn't unify with goal"
  return le.mvarId!

/-- Syntax-directed trivalent volume bound. Goal TV, TC, TV' or TC'. Leaves a cost
comparison goal. Optional terms as additional rules; ensure all implicits specified
(use `@` for polymorphic rules). -/
syntax "tvolume" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| tvolume $[[$rules,*]]?) => withMainContext do
  let mut locals := #[]
  if let some rules := rules then
    for t in rules.getElems do
      let h ← instantiateMVars (← elabTermEnsuringType t none)
      if h.hasMVar || (← instantiateMVars (← inferType h)).hasMVar then
        throwErrorAt t "metavariables in rule"
      locals := locals.push h
  replaceMainGoal [← solve (← getMainGoal) locals]

end

end OAI.Geometry.Langlands.EF.VolumeTac
