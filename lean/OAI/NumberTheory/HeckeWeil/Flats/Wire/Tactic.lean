module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Deck

namespace OAI.NumberTheory.HeckeWeil.Flats.Wire

open Lean Meta

public meta section

initialize registerTraceClass `hw.wire
initialize registerTraceClass `hw.wire.match

structure Task where
  σ : Expr
  a : Expr
  bus : Expr
  deck : Expr
  x : Expr
  deriving Inhabited

structure Claim extends Task where
  k : Expr
  gateBus : Option Expr := none
  deriving Inhabited

def claim? (type : Expr) : Option Claim := do
  match_expr (meta := false) type.headBeta.consumeMData with
  | Cost σ a bus deck x k => return {σ, a, bus, deck, x, k}
  | Gates σ a g bus x k =>
    return {σ, a, bus, deck := mkApp2 (mkConst ``Deck.own) σ g, x, k, gateBus := some g}
  | _ => none

-- Head beta only (let syntax matters).
partial def hb (e : Expr) : Expr :=
  match e with
  | .app f x =>
    let f := hb f
    if f.isLambda then hb (f.bindingBody!.instantiate1 x)
    else mkApp f x
  | .mdata _ e => hb e
  | _ => e

def bodyOf (f : Expr) := hb (mkApp (f.liftLooseBVars 0 1) (.bvar 0))

def lam (t b : Expr) : Expr := .lam `s t b .default

def Task.body (t : Task) := bodyOf t.x

/-- none = flex head. -/
def key? (body : Expr) : Option (Name × Nat) := do
  let h ← match body.getAppFn with
    | .bvar .. | .mvar .. => none
    | .const n _ => some n
    | .fvar i => some i.name
    | .lam .. => some `_lam
    | .forallE .. => some `_forall
    | _ => some .anonymous

  return (h, body.getAppNumArgs)

structure Rule where
  type : Expr
  proof : Expr
  key : Option (Name × Nat)
  params : List Name
  priority : Nat
  localHint : Bool
  deriving Inhabited

def tail (t : Expr) : Expr :=
  match t with
  | .forallE _ _ b _ => tail b
  | _ => t

def mkRule (type proof : Expr) (params : List Name := []) (priority := 10000000)
    (localHint := true) : CoreM Rule := do
  let some c := claim? (tail type) | throwError "expected Cost/Gates: {type}"
  return { type, proof, key := key? c.body, params, priority, localHint }

inductive Entry
  | rule (r : Rule)
  | unfold (n : Name)
  deriving Inhabited

structure Rules where
  table : Std.HashMap (Option (Name × Nat)) (List Rule) := {}
  unfolds : NameSet := {}
  deriving Inhabited

def Rules.add (rs : Rules) : Entry → Rules
  | .unfold n => { rs with unfolds := rs.unfolds.insert n }
  | .rule r =>
    let (hi, lo) := (rs.table.getD r.key []).span (·.priority > r.priority)
    { rs with table := rs.table.insert r.key (hi ++ r :: lo) }

initialize ruleExt : SimpleScopedEnvExtension Entry Rules ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := Rules.add
  }

syntax (name := wire_rule) "wire_rule" (ppSpace num)? : attr

initialize registerBuiltinAttribute {
  name := `wire_rule
  descr := "circuit cost rule"
  add := fun name stx kind => do
    let info ← getConstInfo name
    if info.isDefinition then
      ruleExt.add (.unfold name) kind
    else
      let pr ← match stx with
        | `(attr| wire_rule $p) => pure p.getNat
        | _ => pure 1000
      let pf := mkConst name (info.levelParams.map mkLevelParam)
      ruleExt.add (.rule (← mkRule info.type pf info.levelParams pr false)) kind
}

structure Solution extends Task where
  k : Expr
  pf : Expr
  deriving Inhabited

def Task.done (t : Task) (pf : Expr) : MetaM Solution := do
  let ty ← inferType pf
  let some c := claim? ty | throwError "unexpected: {ty}"
  return ⟨t, c.k, pf⟩

inductive Ext
  | add (deck a bus x : Expr)
  | pull (deck τ f : Expr)
  deriving Inhabited

-- Weaken along deck extensions; use to get deck sources as solutions of cost zero.
def Solution.extend (s : Solution) : Ext → Solution
  | .add deck a bus x =>
    { s with
      deck
      pf := mkAppN (mkConst ``Cost.weaken)
        #[s.σ, s.k, s.a, a, s.bus, bus, s.deck, s.x, s.pf, x] }
  | .pull deck τ f => -- precondition: zero cost
    { s with
      deck
      σ := τ
      x := lam τ (hb (mkApp s.x (bodyOf f)))
      pf := mkAppN (mkConst ``Cost.pull_zero)
        #[s.σ, τ, s.a, s.bus, s.deck, s.x, s.pf, f] }

partial def sources (d : Expr) : List Solution := Id.run do
  match_expr (meta := false) hb d with
  | Deck.add σ a bus D x =>
    let pf := mkApp5 (mkConst ``Cost.last) σ a bus D x
    return ⟨⟨σ, a, bus, d, x⟩, mkNatLit 0, pf⟩ ::
      (sources D).map (·.extend (.add d a bus x))
  | Deck.pull _ τ D f =>
    return (sources D).map (·.extend (.pull d τ f))
  | Deck.src σ a bus x =>
    return [⟨⟨σ, a, bus, d, x⟩, mkNatLit 0, mkApp4 (mkConst ``Cost.src) σ a bus x⟩]
  | Deck.own σ bus =>
    return [⟨⟨σ, σ, bus, d, lam σ (.bvar 0)⟩, mkNatLit 0, mkApp2 (mkConst ``Cost.own) σ bus⟩]
  | _ => return []

structure Ctx extends Oom.Normalizer where
  rules : Rules
  decks : IO.Ref (Std.HashMap Expr (Std.HashMap Expr Solution))

def Ctx.source? (c : Ctx) (t : Task) : MetaM (Option Solution) := do
  let map ← if let some m := (← c.decks.get)[t.deck]? then pure m
    else do
      let mut m := ∅
      for s in (sources t.deck).reverse do
        m := Std.HashMap.insert m (← c.norm s.x) s
      let mv := m
      c.decks.modify (·.insert t.deck mv)
      pure m
  return map[← c.norm t.x]?.map ({ · with toTask := t })

/-- Beta and direct product projections in a pattern. -/
partial def ph (p : Expr) : Expr :=
  let p := hb p
  if p.isAppOfArity ``Prod.fst 3 || p.isAppOfArity ``Prod.snd 3 then
    let x := ph p.appArg!
    if x.isAppOfArity ``Prod.mk 4 then
      ph (if p.isAppOf ``Prod.fst then x.appFn!.appArg! else x.appArg!)
    else p
  else if (p.isAppOf ``Prod.fst || p.isAppOf ``Prod.snd) && p.getAppNumArgs > 3 then
    hb (mkApp (ph p.appFn!) p.appArg!)
  else p

/-- Attempt to match pattern p to term x, given fresh locals (through binders).
x and the locals' types should typically be fully instantiated.
Uses unification too, but tries to respect let (our sharing construct).
For a pattern like ?f s i (distinct locals s,i), try matching directly
by abstracting and checking syntactic occurrences of the fresh locals. -/
partial def matchFn (p x : Expr) (locals : Array Expr := #[]) : MetaM Bool := do
  let p ← instantiateMVars p
  let p := ph p
  let x := hb x
  if p == x then return true
  if !p.hasMVar then return ← withConfig (fun cfg => { cfg with zeta := true }) (isDefEq p x)
  if p.getAppFn.isMVar then
    let args := p.getAppArgs
    if args.all (locals.contains ·) then
      if args.toList.eraseDups.length != args.size then return false
      let mut v ← instantiateMVars x
      for z in args.reverse do
        v := .lam (← z.fvarId!.getDecl).userName (← instantiateMVars (← inferType z))
          (v.abstract #[z]) .default
      if v.hasExprMVar || locals.any (fun z => v.containsFVar z.fvarId!) then return false
      -- direct full-abstraction match
      let m := p.getAppFn.mvarId!
      return ← isDefEq (.mvar m) v
    if p.isApp && x.isApp then
      return (← matchFn p.appFn! x.appFn! locals) && (← matchFn p.appArg! x.appArg! locals)
    return false
  if p.isLambda then
    let ty ← if x.isLambda then pure x.bindingDomain! else do
      let ty ← whnf (← inferType x)
      if ty.isForall then pure ty.bindingDomain! else failure
    unless ← isDefEq p.bindingDomain! ty do return false
    return ← withLocalDeclD p.bindingName! ty fun z =>
      matchFn (mkApp p z) (mkApp x z) (locals.push z)
  if p.isForall && x.isForall then
    unless ← matchFn p.bindingDomain! x.bindingDomain! locals do return false
    return ← withLocalDeclD x.bindingName! x.bindingDomain! fun z =>
      matchFn (p.bindingBody!.instantiate1 z) (x.bindingBody!.instantiate1 z) (locals.push z)
  if p.isApp && p.getAppNumArgs == x.getAppNumArgs &&
      p.getAppFn.constName? == x.getAppFn.constName? then
    unless ← isDefEq p.getAppFn x.getAppFn do return false
    for a in p.getAppArgs, b in x.getAppArgs do
      unless ← matchFn a b locals do return false
    return true
  isDefEq p x

/-- If the gate input is used via product projections, split it appropriately. -/
partial def bundle (σ α f : Expr) : MetaM Expr := do
  -- Syntactic marker, only for the projection-occurrence search.
  let placeholder := mkConst `_bundle_input
  let used := (bodyOf f).instantiate1 placeholder
  lam σ <$> go used α placeholder
where
  go (used a z : Expr) : MetaM Expr := do
    if used.find? (fun e =>
        (e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) &&
         e.appArg! == z) |>.isSome then
      let ty ← whnf a
      if ty.isAppOfArity ``Prod 2 then
        let a := ty.appFn!.appArg!
        let b := ty.appArg!
        let prodConst (n : Name) := mkApp2 (mkConst n ty.getAppFn.constLevels!) a b
        let l ← go used a (mkApp (prodConst ``Prod.fst) z)
        let r ← go used b (mkApp (prodConst ``Prod.snd) z)
        return mkApp2 (prodConst ``Prod.mk) l r
    return mkApp (← mkFreshExprMVar (← mkArrow σ a)) (.bvar 0)

/-- Matched rule, possibly with metavariables for some arguments still to fill in.
May need weakening (`extra`) or composition with another task (`input`).
The latter mechanism is for Gates rules: match their expression to the one
we want by plugging in some input expression (matching the product components
separately, if applicable). -/
structure Match where
  claim : Claim
  proof : Expr
  args : Array Expr
  extra : List Ext := []
  input : Option Task := none
  deriving Inhabited

partial def deckMatch (d deck : Expr) (extra : List Ext := []) : MetaM (Option (List Ext)) := do
  if ← isDefEq d deck then return some extra
  match_expr (meta := false) hb deck with
  | Deck.add _ a bus D x => deckMatch d D (.add deck a bus x :: extra)
  | _ => return none

def Rule.run (r : Rule) (t : Task) : MetaM Match := do
  unless r.localHint || (← getEnv).contains r.proof.constName! do failure
  let us ← r.params.mapM fun _ => mkFreshLevelMVar
  let inst (e : Expr) := if us.isEmpty then e else e.instantiateLevelParams r.params us
  let (args, bi, tgt) ← forallMetaTelescope (inst r.type)
  let some claim := claim? tgt | throwError "bad target: {tgt}"
  let mut input := none
  let mut extra := []
  let mut fn := claim.x
  if let some bus := claim.gateBus then
    let x ← bundle t.σ claim.σ fn
    fn := lam t.σ (mkApp fn (bodyOf x))
    input := some ⟨t.σ, claim.σ, bus, t.deck, x⟩
  else
    unless ← isDefEq claim.σ t.σ do throwError "situations"
    let some delta ← deckMatch claim.deck t.deck | throwError "deck"
    extra := delta
    fn := lam t.σ (bodyOf fn)
  let ok ← withConfig
    (fun cfg => { cfg with zeta := false, zetaDelta := false, zetaUnused := false })
    (matchFn fn (lam t.σ t.body))
  unless ok do throwError "body mismatch with {← instantiateMVars fn}"
  unless ← isDefEq claim.a t.a do throwError "type {claim.a} vs {t.a}"
  -- tc args
  for a in args, b in bi do
    if b.isInstImplicit && !(← a.mvarId!.isAssigned) then
      let ty ← instantiateMVars (← inferType a)
      let .some v ← trySynthInstance ty | throwError "instance {ty}"
      unless ← isDefEq a v do throwError "instance mismatch"
  unless ← isDefEq claim.bus t.bus do throwError "Bus mismatch {claim.bus} vs {t.bus}"
  if let some i := input then
    let x ← instantiateMVars i.x
    let a ← instantiateMVars i.a
    let bus ← instantiateMVars i.bus
    if x.hasMVar || a.hasMVar || bus.hasMVar then throwError "bundle unresolved: {x}"
    input := some { i with x, a, bus }
  return { claim, proof := mkAppN (inst r.proof) args, args, extra, input }

def matchRule? (c : Ctx) (t : Task) (k : Option (Name × Nat)) : MetaM (Option Match) := do
  for r in c.rules.table.getD k [] do
    try return some (← withReducibleAndInstances <| r.run t)
    catch e =>
      trace[hw.wire.match] "{r.proof} failed: {e.toMessageData}"
  return none

def Task.clean (t : Task) : Bool :=
  !(t.σ.hasMVar || t.a.hasMVar || t.bus.hasMVar || t.deck.hasMVar || t.x.hasMVar)

mutual

partial def solve (c : Ctx) (t : Task) : MetaM Solution := withIncRecDepth do
  trace[hw.wire] "solve {t.x}"
  unless t.clean do throwError "mvars at wire subtask {t.x}"
  let b := t.body
  if !b.hasLooseBVars then
    return ⟨t, mkNatLit 0, mkApp5 (mkConst ``Cost.const) t.σ t.a t.bus t.deck b⟩
  if let .letE n a v body _ := b.getAppFn then
    return ← solveLet c t n a v body b.getAppArgs
  if let some sol ← c.source? t then return sol
  if let some key := key? b then
    if let some m ← matchRule? c t (some key) then return ← solveMatch c t m
    if c.rules.unfolds.contains key.1 then
      -- delta at head (with loose bvar)
      if let some e ← delta? b.getAppFn then
        let s ← solve c { t with x := lam t.σ (mkAppN e b.getAppArgs) }
        return { s with toTask := t }
  if let some m ← matchRule? c t none then return ← solveMatch c t m
  throwError "wire: stuck at{indentExpr t.x}\nDeck:{indentExpr t.deck}"


-- Let-bound expression: use bind, computing it just once and adding to the deck.
-- Introduce a fresh let fvar z (computing that expression *as a function*
-- of the situation). Thus downstream we'll have an application, z s, which
-- can use the source rule (even if the situation gets pulled back).
-- Sometimes (e.g. no situation-independent type) we just zeta-reduce.
partial def solveLet (c : Ctx) (t : Task) (n : Name) (a v body : Expr) (args : Array Expr) :
    MetaM Solution := do
  let x z := lam t.σ (mkAppN (body.instantiate1 z) args)
  if !v.hasLooseBVars || !body.hasLooseBVar 0 || a.hasLooseBVars || (← isProp a) then
    let s ← solve c { t with x := x v }
    return { s with toTask := t }
  unless ← isDefEq (← inferType a) (mkSort .one) do
    throwError "wire: expected let-bound data type in Type"
  let bus ← synthInstance (mkApp (mkConst ``Bus) a)
  let f := lam t.σ v
  let sf ← solve c { t with a, bus, x := f }
  withLetDecl n (← mkArrow t.σ a) f fun z => do
    let deck := mkApp5 (mkConst ``Deck.add) t.σ a bus t.deck z
    let y := x (mkApp z (.bvar 0))
    let sy ← solve c { t with deck, x := y }
    let pf := mkAppN (mkConst ``Cost.bind)
      #[t.σ, sf.k, sy.k, a, t.a, bus, t.bus, t.deck, z, y, sf.pf, sy.pf]
    let sol ← t.done pf
    return ⟨t, ← mkLambdaFVars #[z] sol.k, ← mkLambdaFVars #[z] pf⟩

-- Solve premises of the rule. May instantiate metavariables for costs.
partial def solveMatch (c : Ctx) (t : Task) (m : Match) : MetaM Solution := do
  trace[hw.wire] "apply {m.proof.getAppFn}"
  for a in m.args do
    unless ← a.mvarId!.isAssigned do
      let ty ← instantiateMVars (← inferType a)
      if (claim? (tail ty)).isSome then
        forallTelescope ty fun xs tgt => do
          let some p := claim? tgt | throwError "premise {tgt}"
          let s ← solve c p.toTask
          unless ← matchFn p.k s.k xs do
            throwError "premise cost mismatch {p.k} vs {s.k}"
          Oom.commitProof a.mvarId! (← mkLambdaFVars xs s.pf)
  let pf ← instantiateMVars m.proof
  if pf.hasMVar then throwError "unresolved in rule: {pf}"
  let k ← instantiateMVars m.claim.k
  if let some i := m.input then
    let s ← solve c i
    t.done (mkAppN (mkConst ``Cost.map)
      #[t.σ, s.k, k, i.a, t.a, i.bus, t.bus, t.deck, i.x, ← instantiateMVars m.claim.x, s.pf, pf])
  else
    let mut s : Solution := ⟨{ t with deck := ← instantiateMVars m.claim.deck }, k, pf⟩
    for e in m.extra do s := s.extend e
    return { s with toTask := t }

end

open Lean.Elab Tactic

def mkCtx (hints : Array Syntax) : TacticM Ctx := do
  let mut rules := ruleExt.getState (← getEnv)
  for stx in hints.reverse do
    let pf ← instantiateMVars (← elabTermForApply stx (mayPostpone := false))
    if pf.hasMVar then throwError "wire hint must be fully elaborated"
    let ty ← instantiateMVars (← inferType pf)
    if let some n := pf.constName? then
      if (claim? (tail ty)).isNone then
        rules := rules.add (.unfold n)
        continue
    rules := rules.add (.rule (← mkRule ty pf))
  return ⟨← Oom.normalizer, rules, ← IO.mkRef ∅⟩

end
end OAI.NumberTheory.HeckeWeil.Flats.Wire

namespace OAI.NumberTheory.HeckeWeil.Flats

open Lean Meta Elab Tactic Wire

public meta section

scoped syntax (name := wireTac) "wire" (" [" term,* "]")? : tactic

@[tactic wireTac] def elabWire : Tactic := fun stx =>
  match stx with
  | `(tactic| wire $[[$args,*]]?) => withMainContext do
    let goal ← getMainGoal
    let ty ← instantiateMVars (← goal.getType)
    let some p := claim? ty | throwError "expected Cost/Gates"
    let s ← solve (← mkCtx ((args.map fun a => a.getElems.map (·.raw)).getD #[])) p.toTask
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkLe s.k p.k)
    Oom.commitProof goal
      (mkAppN (mkConst ``Cost.le) #[p.σ, s.k, p.k, p.a, p.bus, p.deck, p.x, s.pf, g])
    replaceMainGoal [g.mvarId!]
  | _ => throwUnsupportedSyntax

end
end OAI.NumberTheory.HeckeWeil.Flats
