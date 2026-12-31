module

public import OAI.MathematicalPhysics.NewtonianGravity.Growth.Rules
public import OAI.MathematicalPhysics.NewtonianGravity.Trop.Tactic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

namespace OAI.MathematicalPhysics.NewtonianGravity.Growth

/-- Cached ordered field structure for `trop`. -/
@[expose] public noncomputable def ground {ι : Type*} (u : Ultrafilter ι) : Trop.Ground :=
  ⟨K u⟩
end OAI.MathematicalPhysics.NewtonianGravity.Growth

public meta section

/-!
## `growth` frontend: pull back and transport

Lower a growth goal to a proof by contradiction over an ultrafilter.
* The goal and each hypothesis should describe asymptotic behavior on some filter.
* Transport an assertion using a `growth_iff` lemma, or built-in support for
  eventualities. We can also use static or pointwise hypotheses by first phrasing
  them as eventualities.
* For a hypothesis on a different filter, first pull it back to the goal filter.
  We traverse automatic projections from `growth_filter` lemmas to support this.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic

open Lean Meta
open Filter

initialize registerTraceClass `OAI.MathematicalPhysics.NewtonianGravity.Growth

private structure Rules where
  iffMap : NameMap (List Name)
  compMap : NameMap (List Name)
  projMap : NameMap (List Name)

/-- Beta/zeta at head (not unfolding local definitions). -/
private def headBZ (e : Expr) : Expr := go e 128
where
  go (e : Expr) : Nat → Expr
    | 0 => e
    | n+1 =>
      match e.getAppFn with
      | .mdata _ f => go (mkAppN f e.getAppArgs) n
      | .letE _ _ value body _ => go (mkAppN (body.instantiate1 value) e.getAppArgs) n
      | .lam .. => if e.isApp then go e.headBeta n else e
      | _ => e

private def key (e : Expr) := (e.getAppFn.constName?).getD .anonymous

private def mkRules : CoreM Rules := do
  let collect (attr : Name) (pick : Expr → Option Expr) (extra : List Name := []) := do
    let mut m : NameMap (List Name) := {}
    for n in ((← labelled attr).toList ++ extra) do
      -- Private declaration may not be available.
      let some c := (← getEnv).find? n | continue
      let some e := pick c.type | continue
      let k := key e
      m := m.insert k (n :: (m.find? k).getD [])
    return m
  let lhs (e : Expr) : Option Expr := do
    let (x, .forallE _ u (.forallE _ h _ _) _) ← e.getForallBody.iff? | none
    guard (u.isAppOfArity ``Ultrafilter 1 && h.isAppOfArity ``LE.le 4)
    guard (!h.appArg!.hasLooseBVar 0)
    return x
  let rec hyp : Expr → Option Expr
    | .forallE _ d b _ =>
      if b.isForall && !b.bindingBody!.isForall then some d else hyp b
    | _ => none
  let src (e : Expr) : Option Expr := do
    let b := e.getForallBody
    guard (b.isAppOfArity ``Tendsto 5)
    return b.appFn!.appArg!
  return {
    iffMap := ← collect `growth_iff lhs [``tendsto_zero_ultra]
    compMap := ← collect `growth_comp hyp
    projMap := ← collect `growth_filter src }

private def useRule? (name : Name) (setup : Array Expr → Expr → MetaM (Array (Expr × Expr)))
    (tail : Array Expr := #[]) :
    MetaM (Option Expr) := commitWhenSome? <| withReducibleAndInstances do
  let c ← mkConstWithFreshMVarLevels name
  let (xs, bi, res) ← forallMetaTelescope (← inferType c)
  let tasks ← setup xs res
  -- Match one application layer, retrying stuck subproblems (notably instances).
  let mut retry := #[]
  for (p, t) in tasks do
    if p.getAppFn.isConst && key p == key t && p.getAppNumArgs == t.getAppNumArgs then
      unless ← isDefEq p.getAppFn t.getAppFn do return none
      for x in p.getAppArgs, y in t.getAppArgs do
        unless ← isDefEq x y do
          unless x.hasMVar do return none
          retry := retry.push (x, y)
    else unless ← isDefEq p t do retry := retry.push (p, t)
  for x in xs, b in bi do
    if b.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let .some val ← trySynthInstance (← instantiateMVars (← inferType x)) | return none
      unless ← isDefEq x val do return none
  for (p, t) in retry do
    unless ← isDefEq p t do return none
  let e ← instantiateMVars (mkAppN c (xs.extract 0 (xs.size-tail.size) ++ tail))
  if e.hasExprMVar then
    trace[OAI.MathematicalPhysics.NewtonianGravity.Growth] "unresolved metavars in {name}: {e}"
    return none
  return some e

private structure Index where
  level : Level
  type : Expr

private def Index.ultra (i : Index) := mkApp (mkConst ``Ultrafilter [i.level]) i.type
private def Index.lam (i : Index) (body : Expr) := mkLambda `i .default i.type body

private partial def mkTests (i : Index) (u v e : Expr) : MetaM Expr := withIncRecDepth do
  let e := headBZ e
  if e.isConstOf ``True then return mkApp2 (mkConst ``Tests.yes [i.level]) i.type u
  if e.isConstOf ``False then return mkApp2 (mkConst ``Tests.no [i.level]) i.type u
  if let some (x, y) := e.iff? then return ← bin ``Tests.iffTest x y
  if let some (x, y) := e.and? then return ← bin ``Tests.and x y
  if e.isAppOfArity ``Or 2 then return ← bin ``Tests.or e.appFn!.appArg! e.appArg!
  if e.isAppOfArity ``Ne 3 then
    let eq := mkAppN (mkConst ``Eq e.getAppFn.constLevels!) e.getAppArgs
    return ← mkTests i u v (mkNot eq)
  if let some x := e.not? then return ← mkAppM ``Tests.not #[← mkTests i u v x]
  if let some (x, y) := e.arrow? then
    unless ← isProp x do throwError "growth: unexpected quantifier: {e}"
    return ← bin ``Tests.imp x y
  let args := e.getAppArgs
  if args.size >= 3 then
    let t := args[0]!
    let x := lam e.appFn!.appArg!
    let y := lam e.appArg!
    if !(t.containsFVar v.fvarId!) then
      let eq := e.isAppOfArity ``Eq 3
      let ge := e.isAppOfArity ``GE.ge 4
      let gt := e.isAppOfArity ``GT.gt 4
      let le := ge || e.isAppOfArity ``LE.le 4
      let lt := gt || e.isAppOfArity ``LT.lt 4
      let (x, y) := if ge || gt then (y, x) else (x, y)
      let atom (n) := mkApp4 (mkConst n [i.level]) i.type u x y
      if eq || le || lt then
        if ← isType t ``Real then
          return atom (if eq then ``Tests.eq else if le then ``Tests.le else ``Tests.lt)
        if ← isType t ``Nat then
          return atom (if eq then ``Tests.nat_eq else if le then ``Tests.nat_le else ``Tests.nat_lt)
        if eq then
          if (headBZ e.appArg!).nat? == some 0 then return ← mkAppM ``Tests.veq_zero #[u, x]
          return ← mkAppM ``Tests.veq #[u, x, y]
  -- Handles e.g. interval membership, one step at a time to avoid unfolding ≤ etc.
  let e' ← whnfCore e
  if e != e' then return ← mkTests i u v e'
  if let some e' ← unfoldDefinition? e then return ← mkTests i u v e'
  throwError "growth: not a supported comparison: {e}"
where
  lam (t) := i.lam (t.abstract #[v])
  bin n x y := do mkAppM n #[← mkTests i u v x, ← mkTests i u v y]
  isType t n := withReducible <| isDefEq t (mkConst n)

private def eventuallyIff (e : Expr) : MetaM Expr := do
  -- e : Eventually p l
  let args := e.getAppArgs
  let i : Index := ⟨e.getAppFn.constLevels!.head!, args[0]!⟩
  let p := args[1]!
  withLocalDeclD `u i.ultra fun u => do
    let h ← withLocalDeclD `i i.type fun v => do
      let h ← instantiateMVars (← mkTests i u v (mkApp p v))
      if h.hasExprMVar then throwError "growth: unresolved metavariable in test"
      if h.containsFVar v.fvarId! then throwError "growth: unexpected dependence"
      return h
    let q ← mkLambdaFVars #[u] (← inferType h).appArg!
    return mkApp5 (mkConst ``Tests.ultra [i.level]) i.type args[2]! p q (← mkLambdaFVars #[u] h)

private def hasRule (rules : Rules) (e : Expr) : Bool :=
  e.isAppOfArity ``Filter.Eventually 3 || rules.iffMap.contains (key e)

private def translate (rules : Rules) (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``Filter.Eventually 3 then return ← eventuallyIff e
  for n in (rules.iffMap.find? (key e)).getD [] do
    if e.isAppOfArity ``Tendsto 5 then
      let dst := key e.appArg!
      if (n == ``top_ultra || n == ``nat_top_ultra) && dst != ``atTop ||
         n == ``bot_ultra && dst != ``atBot ||
         (n == ``tendsto_zero_ultra || n == ``tendsto_ultra) && dst != ``nhds then continue
    if let some h ← useRule? n fun _ r => pure #[(r.appFn!.appArg!, e)] then return h
  throwError "growth: no ultrafilter translation rule matches{indentExpr e}"

private partial def normProp (e : Expr) : MetaM Expr := do
  let e := headBZ e
  let names := [``EventuallyEq, ``EventuallyLE, ``Function.comp, ``Asymptotics.IsEquivalent]
  if names.contains (key e) then
    if let some e' ← unfoldDefinition? e then return ← normProp e'
  return e

/-- A filter reachable from the goal filter (with a `Tendsto` proof,
except `none` for the starting point). -/
private structure Via where
  dst : Expr
  proof : Option Expr

/-- Given a `Via` with a known filter target (possibly an alias), retrieve its domain. -/
private def Via.index (v : Via) : MetaM Index := do
  let type ← inferType v.dst
  unless type.isAppOfArity ``Filter 1 do
    throwError "growth: expected Filter, got {type}"
  return ⟨type.getAppFn.constLevels!.head!, type.appArg!⟩

private partial def projections (rules : Rules) (via : Via) (acc : Array Via := #[]) :
    MetaM (Array Via) := do
  if acc.any (fun x => x.dst == via.dst) then return acc
  let mut acc := acc.push via
  if acc.size > 32 then throwError "growth: too many filters"

  for n in (rules.projMap.find? (key via.dst)).getD [] do
    let some h ← useRule? n (fun _ r => pure #[(r.appFn!.appArg!, via.dst)]) | continue
    let dst := (← inferType h).appArg!
    let h ← match via.proof with
      | none => pure h
      | some h₀ => mkAppM ``Tendsto.comp #[h, h₀]
    acc ← projections rules ⟨dst, some h⟩ acc
  return acc

private def pullback (rules : Rules) (p h via : Expr) : MetaM Expr := do
  let tv ← inferType via
  for n in (rules.compMap.find? (key p)).getD [] do
    let setup (xs : Array Expr) _ := do
      return #[(← inferType xs[xs.size-2]!, p), (← inferType xs[xs.size-1]!, tv)]
    if let some hp ← useRule? n setup #[h, via] then return hp
  throwError "growth: can't pull back{indentExpr p}\nalong{indentExpr tv}"

/-- A static real inequality, used for exponents. -/
private structure Gap where
  lhs : Expr
  rhs : Expr
  relation : Name
  proof : Expr

private structure Context extends Index where
  u : Expr
  field : Expr

private structure Setup extends Context where
  l : Expr
  hu : Expr
  rules : Rules
  paths : Array Via

private structure Inputs where
  proofs : Array Expr := #[]
  gaps : Array Gap := #[]

private def via? (ctx : Setup) (dst : Expr) : MetaM (Option Via) :=
  withReducibleAndInstances <| ctx.paths.findM? (fun v => isDefEq dst v.dst)

-- Add an input proof to the problem, pulling it back if necessary.
-- To extract the filter for testing this, in general we can use the
-- translation lemma itself (we know the syntax of its RHS). But for
-- eventualities and generated facts we can get it directly.
private def fact (ctx : Setup) (acc : Inputs) (p h : Expr) (viaHint : Option Via := none) :
    MetaM Inputs := do
  let mut via?₀ := viaHint
  if via?₀.isNone && p.isAppOfArity ``Filter.Eventually 3 then
    via?₀ ← via? ctx p.appArg!
  let mut iff? := none
  if via?₀.isNone then
    let iff ← translate ctx.rules p
    iff? := some iff
    let rhs := (← inferType iff).appArg!
    let dst := rhs.bindingBody!.bindingDomain!.appArg!
    via?₀ ← via? ctx dst
  let some via := via?₀ | throwError "growth: no path to filter in{indentExpr p}"
  let mut p' := p
  let mut h' := h
  if let some hp := via.proof then
    h' ← pullback ctx.rules p h hp
    p' ← inferType h'
    iff? := none
  let iff ← match iff? with
    | some iff => pure iff
    | none => translate ctx.rules p'
  let rhs := (← inferType iff).appArg!
  let proof := mkApp6 (mkConst ``Iff.mp) p' rhs iff h' ctx.u ctx.hu
  return { acc with proofs := acc.proofs.push proof }

private def addGap (acc : Inputs) (p h : Expr) : MetaM Inputs := do
  let n := key p
  if ! [``Eq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].contains n then return acc
  if !(← withReducible <| isDefEq p.getAppArgs[0]! (mkConst ``Real)) then return acc
  let lhs := p.appFn!.appArg!
  let rhs := p.appArg!
  let gap : Gap :=
    if n == ``GE.ge then ⟨rhs, lhs, ``LE.le, h⟩
    else if n == ``GT.gt then ⟨rhs, lhs, ``LT.lt, h⟩
    else ⟨lhs, rhs, n, h⟩
  return { acc with gaps := acc.gaps.push gap }

private partial def lowerHyp (ctx : Setup) (acc : Inputs) (p h : Expr) : MetaM Inputs := do
  let p ← normProp p
  if hasRule ctx.rules p then return ← fact ctx acc p h
  if let some (x, y) := p.and? then
    let acc ← lowerHyp ctx acc x (mkApp3 (mkConst ``And.left) x y h)
    return ← lowerHyp ctx acc y (mkApp3 (mkConst ``And.right) x y h)
  -- A universal pointwise hypothesis, on the domain of one of our filters.
  if p.isForall then
    for v in ctx.paths do
      let i ← v.index
      if ← withReducibleAndInstances <| isDefEq p.bindingDomain! i.type then
        let he := mkApp4 (mkConst ``Filter.Eventually.of_forall [i.level])
          i.type (i.lam p.bindingBody!) v.dst h
        return ← fact ctx acc (← inferType he) he (some v)
  -- Otherwise expect a static proposition; use the same translation as
  -- within Eventually.
  let acc ← addGap acc p h
  let pred := ctx.lam p
  let he := mkApp4 (mkConst ``Filter.Eventually.of_forall [ctx.level])
    ctx.type pred ctx.l (ctx.lam h)
  fact ctx acc (← inferType he) he (some ⟨ctx.l, none⟩)

private def ambient (ctx : Setup) (acc : Inputs) (v : Via) : MetaM Inputs := do
  let t := v.dst
  if t.isAppOfArity ``atTop 2 || t.isAppOfArity ``atBot 2 then
    let α := t.appFn!.appArg!
    if α.isConstOf ``Real || (t.isAppOfArity ``atTop 2 && α.isConstOf ``Nat) then
      let proof := mkApp2 (mkConst ``tendsto_id [0]) α t
      return ← fact ctx acc (← inferType proof) proof (some v)
  return acc

/-- The translation lemma and reachable filters are also used to assist
elaboration of input hypotheses, so we compute them in advance. -/
private structure Plan where
  rules : Rules
  goal : Expr
  iff : Expr
  paths : Array Via

/-- If an input hypothesis has unresolved filter, try to match to goal filter
or one of its projections before completing elaboration. -/
private def fillFilter (plan : Plan) (p : Expr) : MetaM Unit := withReducibleAndInstances do
  if !p.hasExprMVar then return
  let p ← normProp p
  if hasRule plan.rules p then
    for a in p.getAppArgs do
      if (← inferType a).isAppOfArity ``Filter 1 then
        if !a.hasExprMVar then return
        for v in plan.paths do
          if ← isDefEq a v.dst then return
        return

private def prepare (goal : Expr) : MetaM Plan := do
  let rules ← mkRules
  let goal ← normProp goal
  let iff ← translate rules goal
  let rhs := (← inferType iff).appArg!
  let paths ← projections rules ⟨rhs.bindingBody!.bindingDomain!.appArg!, none⟩
  return ⟨rules, goal, iff, paths⟩

/-- Lower a goal and hypotheses to the language of an ordered field with gauges.
The solver receives proofs; must return a proof of False. -/
private def lower (plan : Plan) (hs : Array Expr)
    (solve : Context → Inputs → MetaM Expr) : MetaM Expr := do
  let { rules, goal, iff, paths } := plan
  let rhs := (← inferType iff).appArg!
  let dom := rhs.bindingDomain!
  let i : Index := ⟨dom.getAppFn.constLevels!.head!, dom.appArg!⟩
  let l := rhs.bindingBody!.bindingDomain!.appArg!

  withLocalDeclD `u dom fun u => do
    let huTy := rhs.bindingBody!.bindingDomain!.instantiate1 u
    withLocalDeclD `hu huTy fun hu => do
      let ctx : Setup := {
        toIndex := i
        field := mkApp2 (mkConst ``K [i.level]) i.type u
        u, hu, l, rules, paths
      }
      let conc := rhs.bindingBody!.bindingBody!.instantiateRev #[u, hu]
      withLocalDeclD `hn (mkNot conc) fun hn => do
        let mut inputs : Inputs := { proofs := #[hn] }
        for h in hs do inputs ← lowerHyp ctx inputs (← instantiateMVars (← inferType h)) h
        for v in paths do inputs ← ambient ctx inputs v
        let falseProof ← solve ctx.toContext inputs
        let concProof := mkApp2 (mkConst ``Classical.byContradiction) conc
          (← mkLambdaFVars #[hn] falseProof)
        let proof ← mkLambdaFVars #[u, hu] concProof
        return mkApp4 (mkConst ``Iff.mpr) goal rhs iff proof

end OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic

/-!
## `growth` frontend: recursive expansion

Express both sides of the transport in a common language of comparisons between
arithmetic expressions in a single ordered field. The atoms in these expressions
encode values of functions or their magnitudes. Use rewriting to expand e.g.
`val u (f*g)` as `val u f * val u g`. Generate side facts about other terms
(e.g. `mag u (f+g)` satisfies the triangle inequalities), also recursively expanded.
Also generate the facts about logs and powers from `Rules`.

Intended to reduce/eliminate proof search over definitionally equal expressions or
expensive checking by defeq. As usual such a tactic assumes canonical instances
throughout; like `ring` etc., if used with nonstandard meanings of operations
this could cause the kernel to reject the declaration.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
open Lean Meta

private structure Ctx extends Context where
  -- temporary local variable at the evaluation index
  v : Expr
  gaps : Array Gap

/-- A normalised expression and, if not definitional, the proof. -/
private structure Rep where
  out : Expr
  proof : Option Expr
deriving Inhabited

/-- Caches and worklist of proofs (the input and any extra facts generated). -/
private structure State where
  reps : ExprMap Rep := {}
  nf : ExprMap Expr := {}
  bases : ExprSet := {}
  todo : Array Expr := #[]

private abbrev M := ReaderT Ctx <| StateRefT State MetaM

private def emit (p : Expr) : M Unit :=
  modify fun s => { s with todo := s.todo.push p }

private def Ctx.lam (ctx : Ctx) (body : Expr) :=
  ctx.toIndex.lam (body.abstract #[ctx.v])

private def arity? : Name → Option Nat
  | ``HAdd.hAdd | ``HSub.hSub | ``HMul.hMul | ``HDiv.hDiv | ``HPow.hPow | ``HSMul.hSMul => some 6
  | ``Pow.pow | ``SMul.smul => some 5
  | ``Add.add | ``Sub.sub | ``Mul.mul | ``Div.div | ``Max.max | ``Min.min
  | ``NPow.npow => some 4
  | ``Neg.neg | ``Inv.inv | ``OfNat.ofNat => some 3
  | ``Zero.zero | ``One.one => some 2
  | _ => none

private def reduce? (e : Expr) : M (Option Expr) := do
  let e' := headBZ e
  if e != e' then return some e'
  let fn := e.getAppFn
  let some n := fn.constName? | return none
  if n == ``Function.comp || n == ``id || n == ``Function.const then
    return ← unfoldDefinition? e
  if let some k := arity? n then
    if e.getAppNumArgs > k then
      return ← withReducibleAndInstances (unfoldDefinition? e)
  if e.isAppOfArity ``Prod.fst 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then
    return some e.appArg!.appFn!.appArg!
  if e.isAppOfArity ``Prod.snd 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then
    return some e.appArg!.appArg!
  return none

private def dependsOn (e : Expr) (v : FVarId) : Bool :=
  (e.abstract #[mkFVar v]).hasLooseBVars

-- `canon`: Normalize beta/zeta and some common definitional reductions, like
-- pointwise operations and composition, even in nested expressions. We also
-- need this for deciding if an expression depends on the index (hence the
-- special role of `v`). Cache this separately so that we don't repeat work
-- when recursing into subterms.
private partial def canon (e : Expr) : M Expr := do
  if let some r := (← get).nf[e]? then return r
  let t := e.consumeMData
  let r ← go (← read).v.fvarId! t
  modify fun s => { s with nf := s.nf.insert e r }
  return r
where
  go v t := do
    checkSystem "growth"
    if let some t' ← reduce? t then return ← canon t'
    if !t.isApp then return t
    let mut telescope := mkSort .zero
    if let some n := t.getAppFn.constName? then telescope := (← getConstInfo n).type
    let mut args := t.getAppArgs
    -- Recurse into explicit arguments, and any arguments depending on the index.
    for i in [:args.size] do
      let a := args[i]!
      if !telescope.isForall || telescope.binderInfo.isExplicit || dependsOn a v then
        args := args.set! i (← canon a)
      if telescope.isForall then telescope := telescope.bindingBody!
    let t' := mkAppN t.getAppFn args
    if t' != t then
      if let some t'' ← reduce? t' then return ← canon t''
    return t'

private def Ctx.fact (ctx : Ctx) (n : Name) (args : Array Expr := #[]) :=
  mkAppN (mkApp2 (mkConst n [ctx.level]) ctx.type ctx.u) args

-- A large but fixed exponent to bound logs.
private def logExponent := toExpr (1000000000000 : Nat)

/-! ### Power rules

`num?` and `scale` provide a simple evaluator and correctness proofs for small
rational coefficients. We use kernel defeq at `Rat` for the arithmetic. The
resulting proofs are used for powers, including coefficients in linear combinations
of exponents.

`symbolPower` treats an occurrence of a power with a symbolic exponent, and adds
facts about that family of powers, in particular all relations from
exponent inequalities on that base. `factorRule` decomposes the exponents and
adds the necessary facts about formal monomials (`factor`). See `Rules`.
-/

private def natLit? (e : Expr) := e.rawNatLit? <|> e.nat?

private def scientific? (e : Expr) : Option (Nat × Bool × Nat) := do
  guard (key e == ``OfScientific.ofScientific)
  let #[_, _, m, b, d] := e.getAppArgs | none
  let m ← natLit? m
  let d ← natLit? d
  guard (d ≤ 64)
  if b.isConstOf ``true then return (m, true, d)
  guard (b.isConstOf ``false)
  return (m, false, d)

private def realBin (a : Expr) : Bool :=
  if a.getAppNumArgs == 6 then
    let args := a.getAppArgs
    args[0]!.isConstOf ``Real && args[1]!.isConstOf ``Real
  else false

private def num? : Nat → Expr → Option (Rat × Expr)
  | 0, _ => none
  | fuel+1, a => do
    let a := headBZ a
    if let some n := a.nat? then
      return (n, match n with
        | 0 => mkConst ``Num.zero
        | 1 => mkConst ``Num.one
        | _ => mkApp (mkConst ``Num.nat) (mkNatLit n))
    if let some (m, b, d) := scientific? a then
      return ((if b then (m : Rat) / 10^d else m * 10^d),
        mkApp3 (mkConst ``Num.sci) (mkNatLit m) (toExpr b) (mkNatLit d))
    if a.isAppOfArity ``Neg.neg 3 || a.isAppOfArity ``Inv.inv 3 then
      let x := a.appArg!
      let (q, h) ← num? fuel x
      if key a == ``Neg.neg then
        return (-q, mkApp3 (mkConst ``Num.neg) x (toExpr q) h)
      return (q⁻¹, mkApp3 (mkConst ``Num.inv) x (toExpr q) h)

    guard (realBin a)
    let some (op, n) := binOp (key a) | none
    let x := a.appFn!.appArg!
    let y := a.appArg!
    let (q, h) ← num? fuel x
    let (r, k) ← num? fuel y
    let t := op q r
    guard (t.num.natAbs.log2 + t.den.log2 ≤ 512)
    return (t, mkApp6 (mkConst n) x (toExpr q) h y (toExpr r) k)
where
  binOp : Name → Option ((Rat → Rat → Rat) × Name)
    | ``HAdd.hAdd => some ((·+·), ``Num.add)
    | ``HSub.hSub => some ((·-·), ``Num.sub)
    | ``HMul.hMul => some ((·*·), ``Num.mul)
    | ``HDiv.hDiv => some ((·/·), ``Num.div)
    | _ => none

private def scale (a : Expr) (s : Rat × Expr) : Bool × Expr × Expr × Expr :=
  let (q, h) := s
  let d := mkNatLit q.den
  let n := mkNatLit q.num.natAbs
  let r := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Rat) (toExpr (q.num : Rat))
  let pf := if q < 0 then ``mul_num_neg else ``mul_num_pos
  (q < 0, d, n, mkApp6 (mkConst pf) a (toExpr q) h d n r)

private def symbolPower (f a : Expr) : M Unit := do
  let ctx ← read
  emit (ctx.fact ``power_spec #[f, a])
  if (← get).bases.contains f then return
  modify fun s => { s with bases := s.bases.insert f }
  emit (ctx.fact ``factor_one_info #[f, logExponent])
  for h in ctx.gaps do
    if h.relation == ``Eq then
      emit (ctx.fact ``factor_eq #[f, h.lhs, h.rhs, h.proof])
    else
      let n := if h.relation == ``LT.lt then ``factor_gap else ``factor_gap_le
      emit (ctx.fact n #[f, logExponent, h.lhs, h.rhs, h.proof])

private def factorRule (f x : Expr) : M (Option Expr) := do
  let ctx ← read
  let x := headBZ x
  if let some n := x.nat? then
    if n == 0 then return some (ctx.fact ``factor_zero #[f])
    if n == 1 then return none
  let scaled (b a e : Expr) (q : Rat × Expr) : M (Option Expr) := do
    let (neg, d, n, h) := scale a q
    emit (ctx.fact (if neg then ``factor_scale_neg else ``factor_scale_pos)
      #[f, x, b, a, d, n, h, e])
    emit (ctx.fact ``factor_pos #[f, x])
    return none
  if let some q := num? 12 x then
    let e := mkApp (mkConst ``coeff_const) x
    let one := (← inferType e).appArg!.appFn!.appArg!
    return ← scaled one x e q

  if x.isAppOfArity ``Neg.neg 3 then
    return some (ctx.fact ``factor_neg #[f, x.appArg!])
  if realBin x then
    let a := x.appFn!.appArg!
    let b := x.appArg!
    match key x with
    | ``HAdd.hAdd => return some (ctx.fact ``factor_add #[f, a, b])
    | ``HSub.hSub => return some (ctx.fact ``factor_sub #[f, a, b])
    | ``HMul.hMul =>
      if let some q := num? 12 b then
        return ← scaled a b (mkApp2 (mkConst ``coeff_mul) a b) q
      if let some q := num? 12 a then
        return ← scaled b a (mkApp2 (mkConst ``coeff_comm) a b) q
    | ``HDiv.hDiv =>
      let e := mkApp2 (mkConst ``coeff_div) a b
      let ai := (← inferType e).appArg!.appArg!
      if let some q := num? 12 ai then return ← scaled a ai e q
    | _ => pure ()
  emit (ctx.fact ``factor_atom #[f, x])
  return none

/-! ### Vocabulary of operations

Rules take a term at the index, plus auxiliary information (like the whole function,
and its type). They can optionally return an equation to rewrite the term's value
or magnitude. They can issue additional facts. Facts and rewrite RHSs are recursively
processed, by the algorithm below. Purely real operations usually
have no need for typeclass search; rules for magnitudes try applications via `mkAppM`.
-/

private def app? (n : Name) (args : Array Expr) : M (Option Expr) := do
  let r ← liftMetaM (observing? <| withReducibleAndInstances <| mkAppM n args)
  let v := (← read).v
  return r.filter fun e => !dependsOn e v.fvarId!

private def side (n : Name) (args : Array Expr) : M Unit := do
  if let some h ← app? n args then emit h

/-- Extra magnitude estimates for certain operations, whether producing
real scalars or vectors. -/
private def extra (t : Expr) : M Unit := do
  let ctx ← read
  match key t, t.getAppNumArgs with
  | ``Prod.fst, 3 | ``Prod.snd, 3 => side ``mag_parts #[ctx.u, ctx.lam t.appArg!]
  | ``inner, 5 =>
      side ``mag_inner #[t.getAppArgs[0]!, ctx.u, ctx.lam t.appFn!.appArg!, ctx.lam t.appArg!]
  | ``DFunLike.coe, 6 =>
      if key (t.getAppArgs[0]!) == ``ContinuousLinearMap then
        side ``mag_clm #[ctx.u, ctx.lam t.appFn!.appArg!, ctx.lam t.appArg!]
  | _, _ => pure ()

private def magRule (E f t : Expr) : M (Option Expr) := do
  let ctx ← read
  if ← withReducible <| isDefEq E (mkConst ``Real) then
    return some (ctx.fact ``mag_real #[f])
  let r ← visit ctx
  if r.isNone then
    extra t
    side ``mag_nonneg #[ctx.u, f]
    if !dependsOn t ctx.v.fvarId! then side ``mag_const #[ctx.u, t]
  return r
where
  visit ctx := do
    if t.nat? == some 0 then return ← app? ``mag_zero_eq #[E, ctx.u]
    if t.nat? == some 1 then return ← app? ``mag_one #[E, ctx.u]
    let bin (t : Expr) := #[ctx.u, ctx.lam t.appFn!.appArg!, ctx.lam t.appArg!]
    let same i := withReducibleAndInstances (isDefEq E t.getAppArgs[i]!)
    match key t, t.getAppNumArgs with
    | ``Prod.mk, 4 => return ← app? ``mag_pair (bin t)
    | ``Neg.neg, 3 => return ← app? ``mag_neg #[ctx.u, ctx.lam t.appArg!]
    | ``Inv.inv, 3 => return ← app? ``mag_inv #[ctx.u, ctx.lam t.appArg!]
    | ``Complex.ofReal, 1 => return ← app? ``mag_ofReal #[ctx.u, ctx.lam t.appArg!]
    | ``HAdd.hAdd, 6 => if ← same 0 then side ``mag_add (bin t)
    | ``HSub.hSub, 6 =>
      unless ← same 0 do return none
      -- Decompose a pair difference when one operand is a visible pair.
      if t.appFn!.appArg!.isAppOfArity ``Prod.mk 4 || t.appArg!.isAppOfArity ``Prod.mk 4 then
        if let some r ← app? ``mag_diff (bin t) then return some r
      side ``mag_sub (bin t)
    | ``HSMul.hSMul, 6 =>
      if ← same 1 then return ← app? ``mag_smul (bin t)
    | ``HMul.hMul, 6 =>
      if ← same 0 then
        if let some r ← app? ``mag_mul (bin t) then return some r
        side ``mag_mul_le (bin t)
    | ``HDiv.hDiv, 6 => if ← same 0 then return ← app? ``mag_div (bin t)
    | ``HPow.hPow, 6 =>
      if t.getAppArgs[1]!.isConstOf ``Nat then
        if let some n := natLit? t.appArg! then
          if ← same 0 then return ← app? ``mag_pow #[ctx.u, ctx.lam t.appFn!.appArg!, mkNatLit n]
    | _, _ => pure ()
    return none

private def numeral (n : Nat) (zero one many : Name) : M Expr := do
  let ctx ← read
  if n == 0 then return ctx.fact zero
  if n == 1 then return ctx.fact one
  let x := mkRawNatLit n
  let c ← synthInstance (mkApp (mkConst ``Nat.AtLeastTwo) x)
  if dependsOn c ctx.v.fvarId! then throwError "growth: unexpected numeral instance"
  return ctx.fact many #[x, c]

private def castRule (t : Expr) : M (Option Expr) := do
  let ctx ← read
  let t ← canon t
  if let some n := natLit? t then
    return some (← numeral n ``nat_zero ``nat_one ``nat_ofNat)
  if t.isAppOfArity ``Nat.succ 1 then return some (ctx.fact ``nat_succ #[ctx.lam t.appArg!])
  if t.getAppNumArgs == 6 &&
      t.getAppArgs[0]!.isConstOf ``Nat && t.getAppArgs[1]!.isConstOf ``Nat then
    let x := ctx.lam t.appFn!.appArg!
    let y := ctx.lam t.appArg!
    if key t == ``HAdd.hAdd then return some (ctx.fact ``nat_add #[x, y])
    if key t == ``HMul.hMul then return some (ctx.fact ``nat_mul #[x, y])
    if key t == ``HPow.hPow then
      if let some k := natLit? t.appArg! then return some (ctx.fact ``nat_pow #[x, mkNatLit k])
  emit (ctx.fact ``nat_nonneg #[ctx.lam t])
  return none

private def realBinary : Name → Option Name
  | ``HAdd.hAdd => some ``val_add
  | ``HSub.hSub => some ``val_sub
  | ``HMul.hMul | ``HSMul.hSMul => some ``val_mul
  | ``HDiv.hDiv => some ``val_div
  | _ => none

private def powRule (f β b : Expr) : M (Option Expr) := do
  let ctx ← read
  let b ← canon b
  if dependsOn b ctx.v.fvarId! then return none
  match β.constName? with
  | some ``Nat =>
    if let some n := natLit? b then return some (ctx.fact ``val_pow #[f, mkNatLit n])
  | some ``Int =>
    if let some i := b.int? then
      return some (ctx.fact (if i < 0 then ``val_zpow_neg else ``val_zpow_pos)
        #[f, mkNatLit i.natAbs])
  | some ``Real =>
    if let some q := num? 12 b then
      let (neg, d, n, h) := scale b q
      emit (ctx.fact (if neg then ``rpow_neg else ``rpow_pos) #[f, b, d, n, h])
    else symbolPower f b
  | _ => pure ()
  return none

private def valRule (t : Expr) : M (Option Expr) := do
  let ctx ← read
  if let some n := t.nat? then
    return some (← numeral n ``val_zero ``val_one ``val_ofNat)
  if let some (m, b, d) := scientific? t then
    return some (ctx.fact (if b then ``val_sci_true else ``val_sci_false)
      #[mkNatLit m, mkNatLit d])
  let r ← visit ctx
  if r.isNone then extra t
  if r.isNone || key t == ``HAdd.hAdd || key t == ``HSub.hSub ||
      key t == ``Real.log then
    if !dependsOn t ctx.v.fvarId! then emit (ctx.fact ``val_const #[t])
  return r
where
  visit ctx := do
    match key t, t.getAppNumArgs with
    | ``HPow.hPow, 6 =>
      let args := t.getAppArgs
      if args[0]!.isConstOf ``Real then
        return ← powRule (ctx.lam (← canon args[4]!)) args[1]! args[5]!
    | ``Neg.neg, 3 => return some (ctx.fact ``val_neg #[ctx.lam t.appArg!])
    | ``Inv.inv, 3 => return some (ctx.fact ``val_inv #[ctx.lam t.appArg!])
    | ``abs, 4 => return some (ctx.fact ``val_abs #[ctx.lam t.appArg!])
    | ``Max.max, 4 | ``Min.min, 4 =>
      let n := if key t == ``Max.max then ``val_max else ``val_min
      return some (ctx.fact n #[ctx.lam t.appFn!.appArg!, ctx.lam t.appArg!])

    | ``Nat.cast, 3 => return ← castRule t.appArg!
    | ``norm, 3 => return ← app? ``val_norm #[ctx.u, ctx.lam t.appArg!]
    | ``dist, 4 => return ← app? ``val_dist #[ctx.u, ctx.lam t.appFn!.appArg!, ctx.lam t.appArg!]
    | ``Complex.re, 1 => emit (ctx.fact ``mag_re #[ctx.lam t.appArg!])
    | ``Complex.im, 1 => emit (ctx.fact ``mag_im #[ctx.lam t.appArg!])
    | ``Real.exp, 1 => emit (ctx.fact ``exp_spec #[logExponent, ctx.lam t.appArg!])
    | ``Real.log, 1 =>
      let f := ctx.lam t.appArg!
      emit (ctx.fact ``factor_one_info #[f, logExponent])
      return some (ctx.fact ``val_log #[f])
    | ``Real.rpow, 2 =>
      return some (ctx.fact ``val_rpow #[ctx.lam t.appFn!.appArg!, ctx.lam t.appArg!])
    | ``Real.sqrt, 1 => emit (ctx.fact ``sqrt_spec #[ctx.lam t.appArg!])
    | _, _ =>
      if realBin t then
        if let some lemmaName := realBinary (key t) then
          let args := #[ctx.lam t.appFn!.appArg!, ctx.lam t.appArg!]
          return some (ctx.fact lemmaName args)
    return none

private def rule (atom f t : Expr) : M (Option Expr) := do
  match key atom with
  | ``factor => factorRule f atom.appArg!
  | ``mag => magRule atom.getAppArgs[1]! f t
  | _ => valRule t

/-!
### Substitution and proof construction

We abstract occurrences of `val`/`mag`/`factor` (fully applied)
as leaves in formulas. The grammar is shallow and we can skip nodes such as
instance arguments. The routine assumes operands are over the same ultrafilter
and there's no relevant term within a type/instance.
-/

private structure Holes where
  placeholders : Array Expr := #[]
  atoms : Array Expr := #[]
  memo : ExprMap Expr := {}

-- Avoid traversing instances on common paths. Safe to skip too much: it just
-- means the term remains unchanged (and possibly opaque in the final problem).
private def skip : Name → Nat
  | ``Gauge.LE | ``Gauge.LT | ``Gauge.Eqv => 4
  | ``LE.le | ``LT.lt | ``GT.gt | ``GE.ge => 2
  | ``Eq | ``Ne => 1
  | ``HAdd.hAdd | ``HSub.hSub | ``HMul.hMul | ``HDiv.hDiv | ``HPow.hPow => 4
  | ``Neg.neg | ``Inv.inv | ``Max.max | ``Min.min | ``Nat.cast => 2
  | ``abs | ``OfNat.ofNat => 3
  | ``Bot.bot => 2
  | ``ell => 3
  | _ => 0

private partial def extract (e : Expr) : StateRefT Holes MetaM Expr := do
  if !e.hasFVar then return e
  if let some y := (← get).memo[e]? then return y
  let e' ← visit e
  modify fun s => { s with memo := s.memo.insert e e' }
  return e'
where
  visit e := do
    let e := headBZ e
    if e.isApp then
      if e.isAppOfArity ``val 3 || e.isAppOfArity ``mag 5 ||
          e.isAppOfArity ``factor 4 then
        if e.hasLooseBVars then throwError "growth: atom under binder"
        let p := mkFVar (← mkFreshFVarId)
        modify fun s => { s with atoms := s.atoms.push e, placeholders := s.placeholders.push p }
        return p
      let mut a := e.getAppArgs
      for i in [skip (key e):a.size] do
        a := a.set! i (← extract a[i]!)
      return mkAppN e.getAppFn a
    if e.isForall then
      return e.updateForallE! (← extract e.bindingDomain!) (← extract e.bindingBody!)
    return e

-- After normalizing each extracted atom, produce the new formula and proof.
-- The proof uses substitutions in batches of three (for the atoms requiring
-- propositional, rather than just definitional, equalities).
private def substitute (body : Expr) (hs : Holes) (reps : Array Rep) (proof : Expr) :
    M (Expr × Expr) := do
  let ctx ← read
  let ys := reps.map (·.out)
  let out := body.replaceFVars hs.placeholders ys
  let idx := (Array.range reps.size).filter (fun i => reps[i]!.proof.isSome)
  let mut vals := hs.atoms
  let mut h := proof
  for start in [:idx.size:3] do
    let chunk := idx.extract start (start+3)
    let n := match chunk.size with
      | 1 => ``replace1
      | 2 => ``replace2
      | _ => ``replace3
    let mut pf := mkApp (mkConst n [ctx.level]) ctx.field
    for i in chunk do
      pf := mkApp3 pf hs.atoms[i]! ys[i]! reps[i]!.proof.get!
      vals := vals.set! i hs.placeholders[i]!
    let mut P :=
      (body.replaceFVars hs.placeholders vals).abstract (chunk.map fun i => hs.placeholders[i]!)
    for i in chunk do
      P := mkLambda `x .default ctx.field P
      vals := vals.set! i ys[i]!
    h := mkApp2 pf P h
  return (out, h)

-- Normalize an atom. Recurse into the RHS if a rewrite applies.
private partial def process (a : Expr) : M Rep := do
  if let some r := (← get).reps[a]? then return r
  checkSystem "growth"
  let ctx ← read
  let atom := if key a == ``factor then a.appFn! else a
  let t ← canon (mkApp atom.appArg! ctx.v)
  let f := ctx.lam t
  let mut b := mkApp atom.appFn! f
  if key a == ``factor then b := mkApp b (← canon a.appArg!)
  let r ←
    if let some r := (← get).reps[b]? then pure r
    else if let some proof ← rule b f t then
      -- rewrite RHS atoms only, keeping LHS fixed
      let eq ← inferType proof
      let (body, hs) ← liftMetaM ((extract eq.appArg!).run {})
      let (p, pf) ← substitute (mkApp eq.appFn! body) hs (← hs.atoms.mapM process) proof
      pure ⟨p.appArg!, some pf⟩
    else pure ⟨b, none⟩
  modify fun s => { s with reps := (s.reps.insert b r).insert a r }
  return r

private def run (proofs : Array Expr) : M (Array Expr) := do
  modify fun s => { s with todo := proofs }
  let mut result := #[]
  let mut seen : ExprSet := {}
  let mut i := 0
  repeat
    let some proof := (← get).todo[i]? | break
    checkSystem "growth"
    let p ← inferType proof
    let (body, hs) ← liftMetaM ((extract p).run {})
    let (p', pf) ← substitute body hs (← hs.atoms.mapM process) proof

    unless seen.contains p' do
      -- Even when no rewrite witnesses are needed, the downstream solver wants
      -- the canonical syntax (including definitional normalizations).
      let pf := if p == p' then proof else mkApp2 (mkConst ``id [0]) p' pf
      result := result.push pf
      seen := seen.insert p'
    i := i + 1
  trace[OAI.MathematicalPhysics.NewtonianGravity.Growth] "processed {(← get).reps.size} atoms, {result.size} facts"
  return result

/-- Normalize and generate all facts for the solver. -/
private def expand (ctx : Context) (inputs : Inputs) : MetaM (Array Expr) :=
  withLocalDeclD `index ctx.type fun v => do
    let ctx := { ctx with v, gaps := inputs.gaps : Ctx }
    let (proofs, _) ← (run inputs.proofs ctx).run {}
    return proofs

end OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic

/-! ## Tactic syntax -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
open Lean Meta Elab Tactic

/-- Solve a growth goal from proofs of input hypotheses. -/
private def discharge (plan : Plan) (hs : Array Expr) : MetaM Expr := do
  lower plan hs fun ctx inputs => do
    let facts ← expand ctx inputs
    if ← isTracingEnabledFor `OAI.MathematicalPhysics.NewtonianGravity.Growth then
      for h in facts do trace[OAI.MathematicalPhysics.NewtonianGravity.Growth] "{← inferType h}"
    let g := mkApp2 (mkConst ``ground [ctx.level]) ctx.type ctx.u
    Trop.Encode.run ctx.field ⟨ctx.level, g⟩ (← Trop.Extension.hooks)
      (← facts.mapM fun h => return ⟨← instantiateMVars (← inferType h), h⟩)

syntax &"growth" (" [" term,* "]")? : tactic

private def eval (hyps : Option (Syntax.TSepArray `term ",")) : TacticM Unit := do
  closeMainGoalUsing `growth fun target _ => do
    let goal ← instantiateMVars target
    unless ← isProp goal do throwError "growth: expected a Prop goal"
    if goal.hasExprMVar then throwError "growth: goal has metavariables"
    let plan ← prepare goal
    let mut hs := #[]
    if let some h := hyps then
      for t in h.getElems do
        let e ← withRef t <| runTermElab do
          let e ← Term.elabTerm t none
          fillFilter plan (← instantiateMVars (← inferType e))
          return e
        let e ← instantiateMVars e
        if e.hasExprMVar || (← instantiateMVars (← inferType e)).hasExprMVar then
          throwErrorAt t "growth: input has unsolved metavariables"
        unless ← isProof e do throwErrorAt t "growth: expected a proof"
        hs := hs.push e
    let pf ← instantiateMVars (← discharge plan hs)
    if pf.hasExprMVar then throwError "growth: proof has metavariables"
    return pf

elab_rules : tactic
  | `(tactic| growth $[[$hyps,*]]?) => eval hyps

end OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic

end

/-! ## Examples -/

open OAI.MathematicalPhysics.NewtonianGravity Filter Asymptotics Topology

variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
variable {f g : ι → ℝ} {x y z : ι → E}

example (hf : Tendsto f l atTop) (hg : g =O[l] f) :
    Tendsto (fun i => g i / (f i)^2) l (𝓝 0) := by
  growth [hf, hg]

example (h : x =o[l] y) : (x + y) =Θ[l] y := by
  growth [h]

example (h : ∀ i, ‖x i‖ ≤ f i) : x =O[l] f := by
  growth [h]

example [InnerProductSpace ℝ E] (h : x =O[l] f) (h' : y =O[l] g) :
    (fun i => inner ℝ (x i) (y i)) =O[l] (f * g) := by
  growth [h, h']

example (h : (x - y) =O[l] f) (h' : (y - z) =O[l] f) :
    (x - z) =O[l] f := by
  growth [h, h', fun i => sub_add_sub_cancel (x i) (y i) (z i)]

example (h : Tendsto f l (𝓝 0)) :
    Tendsto Prod.snd (wide l (fun i => Set.Icc 0 (f i))) (𝓝 0) := by
  growth [h, wide_mem]

example : ∀ᶠ t : ℝ in atTop, Real.log t < t ^ (1/4 : ℝ) := by
  growth

example {a : ℝ} (ha : a < 0) :
    (fun n : ℕ => (n : ℝ) ^ (a - 1)) =o[atTop] (fun n => 1 / (n : ℝ)) := by
  growth [ha]
