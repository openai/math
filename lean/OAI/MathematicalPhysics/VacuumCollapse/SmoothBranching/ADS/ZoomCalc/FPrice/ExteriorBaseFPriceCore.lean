module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.ExteriorBaseZReadCore
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# `fprice`: directional inference of price estimates

Implementation file; see `FPrice` for usage and examples.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open Ultra

meta section
open Lean Meta Elab Tactic

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice.match

inductive Dir
| upp | low
deriving Inhabited, BEq, Hashable

inductive Mode
| upp | low | high | both
deriving Inhabited, BEq

def Mode.gives : Mode → Dir → Bool
  | .both, _ | .upp, .upp | .high, .upp | .low, .low => true
  | _, _ => false

def Mode.toName : Mode → Name
  | .upp => ``Price
  | .low => ``Low
  | .high => ``High
  | .both => ``ExactPrice

/-- Rule conclusion or goal, parsed. -/
structure Spec where
  mode : Mode
  type : Expr
  inst : Expr
  price : Expr
  x : Expr
  deriving Inhabited

def Spec.toExpr (s : Spec) :=
  mkApp4 (mkConst s.mode.toName) s.type s.inst s.price s.x

/-- Parse after peeling binders. No delta-reduction necessary where the
proposition head is explicit. -/
partial def spec? (t : Expr) : MetaM (Option Spec) := withIncRecDepth do
  let t := t.headBeta.consumeMData
  unless t.isApp do return none
  match_expr t with
  | Price a i p x => return some ⟨.upp,a,i,p,x⟩
  | Prices.price a i p x => return some ⟨.upp,a,i,p,x⟩
  | Low a i p x => return some ⟨.low,a,i,p,x⟩
  | High a i p x => return some ⟨.high,a,i,p,x⟩
  | ExactPrice a i p x => return some ⟨.both,a,i,p,x⟩
  | _ =>
    let some t ← withReducible <| unfoldDefinition? t | return none
    spec? t

def key (x : Expr) : MetaM ZRead.Key := do
  let some k := ZRead.key? x | throwError
    "fprice: term with unsupported head{indentExpr x}"
  return k

def difference? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HSub.hSub 6 then some (e.getArg! 4, e.appArg!) else none

/-- Extra match filter for differences. Optionally require equal last
(or penultimate) arguments of the two terms. -/
structure Pattern where
  lhs : ZRead.Key
  rhs : ZRead.Key
  same : Bool
  same₁ : Bool
  same₂ : Bool
  deriving Inhabited

def shape (a b : Expr) : MetaM (Option Pattern) := do
  let a ← ZRead.head a
  let b ← ZRead.head b
  return do
    let p ← ZRead.key? a
    let q ← ZRead.key? b
    let h₁ := a.isApp && b.isApp && a.appArg! == b.appArg!
    let h₂ := p.arity > 1 && q.arity > 1 && a.appFn!.appArg! == b.appFn!.appArg!
    return ⟨p, q, a == b, h₁, h₂⟩

def shapeOf (e : Expr) : MetaM (Option Pattern) := do
  let some (a,b) := difference? e | return none
  shape a b

structure Filter where
  diffOnly : Bool
  lhs : Option ZRead.Key
  rhs : Option ZRead.Key
  same : Bool
  same₁ : Bool
  same₂ : Bool
  deriving Inhabited

def Filter.accepts (f : Filter) (diff : Bool) (s : Option Pattern) : Bool :=
  (!f.diffOnly || diff) && match s with
  | none => !f.diffOnly
  | some p =>
    f.lhs.all (· == p.lhs) && f.rhs.all (· == p.rhs) && (!f.same || p.same) &&
    (!f.same₁ || p.same₁) && (!f.same₂ || p.same₂)

def mkFilter (only : Bool) (e : Expr) (fixed : LocalContext) : MetaM Filter := do
  let some p ← shapeOf e | do
    if only then throwError "fprice_diff: expected subtraction rule: {e}"
    return ⟨false,none,none,false,false,false⟩
  let capture := fun (k : ZRead.Key) => match k.head with
    | .var i => if fixed.contains i then some k else none
    | _ => some k
  return ⟨only,capture p.lhs,capture p.rhs,only && p.same, only && p.same₁, only && p.same₂⟩

/-- Head and arity after β/projection. -/
def ruleKey (t : Expr) (only := false) : MetaM (ZRead.Key × Mode × Filter) := do
  let l ← getLCtx
  forallTelescope t fun _ b => do
    let some s ← spec? b | throwError "fprice: not a pricing rule:{indentExpr t}"
    let k ← key (← ZRead.head s.x)
    if let .var i := k.head then
      unless l.contains i do throwError "fprice: variable rule head{indentExpr t}"
    return (k, s.mode, ← mkFilter only (← ZRead.head s.x) l)

structure Entry where
  name : Name
  prio : Nat
  key : ZRead.Key
  mode : Mode
  filter : Filter
  deriving Inhabited

abbrev Entries := Std.HashMap ZRead.Key (List Entry)

initialize rules : SimpleScopedEnvExtension Entry Entries ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m e => m.alter e.key fun r => some
      ((e :: r.getD []).mergeSort (fun a b => b.prio ≤ a.prio))
  }

/-- Register a pricing rule with the directional estimator (`fprice`). -/
scoped syntax (name := fpriceAttr) "fprice" (ppSpace prio)? : attr
attribute [macro fpriceAttr] Attributes.qualified

/-- Register a rule for differences (enabled by `fprice +diff`). -/
scoped syntax (name := fpriceDiffAttr) "fprice_diff" (ppSpace prio)? : attr
attribute [macro fpriceDiffAttr] Attributes.qualified

initialize do
  for (name, only) in [(``fpriceAttr,false), (``fpriceDiffAttr,true)] do
    Attributes.register {
      name, descr := "pricing rule for fprice"
      add := fun n stx k => do
        let p ← getAttrParamOptPrio stx[1]
        let (a,b,f) ← MetaM.run' (ruleKey (← getConstInfo n).type only)
        rules.add ⟨n,p,a,b,f⟩ k
    }

inductive Source
| decl (n : Name)
| hint (e : Expr)

structure Context where
  entries : Entries
  diff : Bool := false
  localHints : Std.HashMap ZRead.Key (List (Mode × Filter × Source)) := {}
  /-- Auction options (`none` to see the inequalities directly). -/
  auction : Option Auction.Options := some priceOptions
  /-- Optional optimization before calling Auction. -/
  quick : Expr → MetaM (Option Expr) := fun _ => pure none
  numbers : Array Expr := #[]
  /-- Track fvars introduced under binders to scope cache reuse. -/
  scope : List FVarId := []
  path : List (Dir × Expr) := []

def ground (e : Expr) : MetaM Unit := do
  if e.hasMVar then throwError "fprice: metavariable in{indentExpr e}"

/-- Add a hint at the front (head and arity). -/
def Context.add (c : Context) (e : Expr) : MetaM Context := do
  let e ← instantiateMVars e
  ground e
  let (k,m,f) ← ruleKey (← inferType e)
  let localHints := c.localHints.alter k fun es => some ((m,f,.hint e) :: es.getD [])
  return { c with localHints }

def mkContext (hints : Array Expr) : MetaM Context := do
  hints.reverse.foldlM Context.add { entries := rules.getState (← getEnv) }

/-- Partial proof after matching. -/
structure Draft where
  spec : Spec
  proof : Expr
  params : Array ZRead.Param

/-- Try unifying against an expression to be priced.
Binder arguments are instantiated from just this match plus instance
synthesis, except for price parameters and premises. -/
def tryDraft? (x : Expr) (src : Source) : MetaM (Option Draft) := do
  let e ← match src with
    | .decl n => mkConstWithFreshMVarLevels n
    | .hint e => pure e
  let (xs,bs,t) ← forallMetaTelescope (← inferType e)
  let ps := ZRead.params xs bs
  let some s ← spec? t | throwError "fprice: rule no longer valid: {e}"
  ZRead.pre s.x x
  if (← observing? (ZRead.synth ps)).isNone then return none
  unless ← isDefEq s.x x do
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice.match] "{e} mismatch: {s.x}, {x}"
    return none
  return some ⟨s,mkAppN e xs,ps⟩

/-- Choose a rule; as a fallback, can apply to a shorter prefix and
project using Pi-like pricing. -/
def choose? (c : Context) (x : Expr) (dir : Dir) :
    MetaM (Option (Draft × Array Expr)) := do
  let some k := ZRead.key? x | return none
  for dn in [0:k.arity+1] do
    if dn ≠ 0 && dir == .low then break
    let arity := k.arity - dn
    let y := x.getBoundedAppFn dn
    let k := { k with arity }
    let pat ← shapeOf y
    for (mode,f,src) in c.localHints[k]?.getD [] do
      if mode.gives dir && f.accepts c.diff pat then
        if let some d ← tryDraft? y src then return some (d, x.getAppArgs.extract arity)
    for e in c.entries[k]?.getD [] do
      if e.mode.gives dir && e.filter.accepts c.diff pat then
        if let some d ← tryDraft? y (.decl e.name) then return some (d,x.getAppArgs.extract arity)
  return none

structure Bound where
  price : Expr
  proof : Expr

/-- Use direction projection of a finished draft, then project any
trailing array arguments. -/
def Draft.finish (d : Draft) (dir : Dir) (args : Array Expr) : MetaM Bound := do
  let s := d.spec
  let p ← instantiateMVars s.price
  ground p
  let proof := match s.mode with
  | .both =>
    let n := if dir == .low then ``ExactPrice.low else ``ExactPrice.price
    mkApp5 (mkConst n) s.type s.inst p s.x d.proof
  | .high => mkApp5 (mkConst ``High.price) s.type s.inst s.x p d.proof
  | .upp | .low => d.proof
  let mut e ← instantiateMVars proof
  for a in args do
    let .forallE _ t .. ← withTransparency .default <| whnf (← inferType e)
      | throwError "fprice: cannot project {e}"
    unless ← isDefEq t (← inferType a) do
      throwError "fprice: cannot specify {e} at {a}"
    e := .app e a
  return ⟨p,e⟩

structure Cache where
  bounds : Std.HashMap (List FVarId × Dir × Expr) Bound := {}
  inequalities : Std.HashMap (List FVarId × Expr) Expr := {}
  goals : Array MVarId := #[]

abbrev M := StateT Cache MetaM

def side (t : Expr) : M Expr := do
  let t ← instantiateMVars t
  ground t
  let e ← mkFreshExprSyntheticOpaqueMVar t
  modify fun s => { s with goals := s.goals.push e.mvarId! }
  return e

/-- Exponent inequality left at e.g. the final step; all exponent
parameters have been synthesized up to here. -/
def inequality (c : Context) (t : Expr) : M Expr := do
  let k := (c.scope, t)
  if let some e := (← get).inequalities[k]? then return e
  let e ← if let some opt := c.auction then
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice] "proving {t}"
    match ← c.quick t with
    | some e => pure e
    | none => pure (← withTransparency .default <| Auction.prove t c.numbers opt)
  else side t
  modify fun s => { s with inequalities := s.inequalities.insert k e }
  return e

def expect (type e : Expr) : MetaM Unit := do
  let t ← inferType e
  unless ← withTransparency .default <| isDefEq type t do
    throwError "fprice: type mismatch\n{t}\nat\n{type}"

/-- Convert the proof with synthesized exponent into one of the requested
type. Unification usually first fills an exponent parameter of the rule
using this one. -/
def Bound.atGoal (c : Context) (b : Bound) (s : Spec) : M Expr := do
  let high := s.mode == .high
  let low := s.mode == .low
  let inMode := if low then Mode.low else .upp
  let goal := { s with price := b.price, mode := inMode }.toExpr
  expect goal b.proof
  if !high && (← isDefEqGuarded b.price s.price) then return b.proof
  let q ← instantiateMVars s.price
  ground q
  let n := if low then ``Low.mono else if high then ``Price.high else ``Price.mono
  let i ← if low then mkLe b.price q else if high then mkLt q b.price else mkLe q b.price
  return mkApp7 (mkConst n) s.type s.inst s.x b.price q b.proof (← inequality c i)

def Context.under (c : Context) (xs : Array Expr) : Context :=
  { c with scope := xs.foldl (fun l x => x.fvarId! :: l) c.scope }

def visit (c : Context) (dir : Dir) (x : Expr)
    (k : Context → M Bound) : M Bound := fun st => withIncRecDepth <| StateT.run (do
  let key := (c.scope,dir,x)
  if let some b := (← get).bounds[key]? then return b
  if c.path.contains (dir,x) then throwError "fprice: rule loop at {x}"
  let b ← k { c with path := (dir,x) :: c.path }
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice] "{b.price} on {x}"
  modify fun s => { s with bounds := s.bounds.insert key b }
  return b) st

/-- Strip explicit binders (but don't whnf to unearth a Pi).
We allow rules with universally quantified premises. -/
def priceType (t : Expr) : MetaM Bool := forallTelescope t fun _ b =>
  return (← spec? b).isSome

def fill (m : MVarId) (e : Expr) : MetaM Unit := do
  if ← m.isAssigned then throwError "fprice: unexpected metavariable assignment"
  unless ← m.checkedAssign e do throwError "fprice: failed to assign metavariable"

mutual

partial def infer (c : Context) (dir : Dir) (x : Expr) : M Bound := do
  let x ← ZRead.head x
  visit c dir x fun c => do
    if let some (d, args) ← choose? c x dir then
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice] "rule for {x}: {d.proof}"
      proveParams c d.params
      d.finish dir args
    else
      if let .lam n t body bi := x then
        if dir == .upp then
          return ← withLocalDecl n bi t fun a => do
            let b ← infer (c.under #[a]) dir (body.instantiate1 a)
            if b.price.containsFVar a.fvarId! then
              throwError "fprice: nonconstant array price {b.price}"
            return ⟨b.price, ← mkLambdaFVars #[a] b.proof⟩
      let y? ← withReducible <| unfoldDefinition? x
      if let some y := y? then return ← infer c dir y
      if let some i := x.getAppFn.fvarId? then
        if let some v := (← i.getDecl).value? then
          return ← infer c dir (mkAppN v x.getAppArgs)
      let kind := if dir == .low then "lower" else "upper"
      throwError "fprice: no {kind} rule at {x}"

/-- Recursively solve the pricing premises in declaration order, then
return remaining proof obligations. -/
partial def proveParams (c : Context) (ps : Array ZRead.Param) : M Unit := do
  for { id := m, .. } in ps do
    unless ← m.isAssigned do
      let t ← instantiateMVars (← m.getType)
      if ← priceType t then fill m (← prove c t)
  for { id := m, .. } in ps do
    unless ← m.isAssigned do
      let t ← instantiateMVars (← m.getType)
      unless ← isProp t do throwError "fprice: unresolved rule parameter: {t}"
      fill m (← side t)

/-- Build a proof for the given type (an exponent metavariable is
usually assigned by unification). -/
partial def prove (c : Context) (t : Expr) : M Expr :=
  forallTelescope t fun xs t => do
    let some s ← spec? t | throwError "fprice: not a pricing goal {t}"
    for x in xs do ground (← inferType x)
    ground s.x
    let c := c.under xs
    let e ← if s.mode == .both then do
      let upper ← (← infer c .upp s.x).atGoal c { s with mode := .upp }
      let lower ← (← infer c .low s.x).atGoal c { s with mode := .low }
      pure (mkApp6 (mkConst ``ExactPrice.mk) s.type s.inst s.price s.x upper lower)
    else
      let dir := if s.mode == .low then Dir.low else .upp
      (← infer c dir s.x).atGoal c s
    mkLambdaFVars xs e
end

def auditGoals (s : Cache) (e : Expr) : MetaM Unit := do
  for m in ← getMVarsNoDelayed e do
    unless s.goals.contains m do throwError "fprice: unresolved metavariable {mkMVar m}"

/-- Tactic result, including any auxiliary goals. -/
def solve (c : Context) (t : Expr) : MetaM (Expr × List MVarId) :=
  withTransparency .implicit do
    let t ← instantiateMVars t
    ground t
    let (e,s) ← (prove c t).run {}
    auditGoals s e
    return (← instantiateMVars e, s.goals.toList)

/-- Allow ordinary holes within hint terms. -/
def elabRule (t : Term) : TacticM Expr := withNewMCtxDepth do
  let e ← elabTerm t none
  let e := (← abstractMVars e (levels := false)).expr
  ground e
  return e

syntax fpArgs := (" +" ident)* (" [" term,* "]")? (" with " "[" term,* "]")?

def parseArgs (s : TSyntax ``fpArgs) (options : Auction.Options := priceOptions) :
    TacticM Context := do
  let `(fpArgs| $[+$flags:ident]* $[[$hs,*]]? $[with [$ts,*]]?) := s
    | throwUnsupportedSyntax
  let hints ← if let some hs := hs then hs.getElems.mapM elabRule else pure #[]
  let c ← mkContext hints
  let numbers ← if let some ts := ts then ts.getElems.mapM (elabTerm · none) else pure #[]
  for n in numbers do
    ground n
    unless ← isProp (← inferType n) do throwError "fprice: not a proof: {n}"
  let mut diff := false
  let mut auction := some options
  for i in flags do
    if i.getId.eraseMacroScopes == `diff then diff := true
    else if i.getId.eraseMacroScopes == `goals then auction := none
    else throwErrorAt i "fprice: unknown flag"
  return { c with diff, auction, numbers }

def run (s : TSyntax ``fpArgs) (options : Auction.Options := priceOptions) : TacticM Unit :=
  withMainContext do
    let c ← parseArgs s options
    let goal ← getMainGoal
    let (e,gs) ← solve c (← goal.getType)
    fill goal e
    replaceMainGoal gs

/-- Prove price estimates by forward rules. See the `FPrice` module
for rules and usage. -/
scoped elab "fprice" a:fpArgs : tactic => run a

end

theorem drift {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {p : ℝ} (x y : A)
    (h : Price p (x-y)) (g : Price p y) : Price p x :=
  sub_add_cancel x y ▸ h.add g

meta section
open Lean Meta Elab Tactic

/-- A set of priced-difference rules to be used for symbolic changes
`x ⇝ y`, estimating the price of `x - y` afterwards. -/
abbrev Moves := Std.HashMap ZRead.Key (List Expr)

def movesOf (hs : Array Expr) : MetaM Moves := do
  hs.reverse.foldlM (init := {}) fun tab e => do
    let k ← forallTelescope (← inferType e) fun _ t => do
      let some s ← spec? t | throwError "fslide: expected pricing rule: {t}"
      let some (x,_) := difference? (← ZRead.head s.x) |
        throwError "fslide: expected difference rule: {s.x}"
      key (← ZRead.head x)
    return tab.alter k fun r => some (e :: r.getD [])

/-- Single-pass, top-down shift at matching subterms. Only recurse into
nondependent explicit arguments; when recursing under lambda preserve
the whole type including binder type. -/
partial def changeBy (ms : Moves) (x : Expr) : MetaM Expr := withIncRecDepth do
  let x ← ZRead.head x
  if let some k := ZRead.key? x then
    for e in ms[k]?.getD [] do
      let (xs,bs,t) ← forallMetaTelescope (← inferType e)
      let some s ← spec? t | continue
      let some (u,v) := difference? (← ZRead.head s.x) | continue
      ZRead.pre u x
      if (← observing? (ZRead.synth (ZRead.params xs bs))).isNone then continue
      if ← isDefEq u x then
        let y ← instantiateMVars v
        ground y
        expect (← inferType x) y
        return y
  if let .lam n t b bi := x then
    return ← withLocalDecl n bi t fun a => do
      let y ← changeBy ms (b.instantiate1 a)
      mkLambdaFVars #[a] y
  unless x.isApp do return x
  let mut y := x.getAppFn
  let mut t ← inferType y
  for a in x.getAppArgs do
    let .forallE _ _ b bi ← withTransparency .all <| whnf t
      | throwError "fslide: not a function: {y}"
    t := b.instantiate1 a
    let v ← if bi.isExplicit && !b.hasLooseBVar 0 then changeBy ms a else pure a
    y := mkApp y v
  return y

/-- Replace subterms of the argument in a price goal, proving price
bounds on the difference. -/
def slide (goal : MVarId) (hs : Array Expr) (c : Context) : MetaM (List MVarId) :=
  withTransparency .implicit do
    let t ← instantiateMVars (← goal.getType)
    ground t
    let some s ← spec? t | throwError "fslide: not a Price goal"
    unless s.mode == .upp do throwError "fslide: not a Price goal"
    let c ← hs.reverse.foldlM Context.add { c with diff := true }
    let y ← changeBy (← movesOf hs) s.x
    if y == s.x then throwError "fslide: no change"
    let e ← mkAppOptM ``drift #[some s.type, some s.inst, none, none, some s.price,
      some s.x, some y]
    let .forallE _ t (.forallE _ u ..) _ ← inferType e | throwError "fslide"
    let (g, gs) ← solve c t
    let main ← mkFreshExprSyntheticOpaqueMVar u
    fill goal (mkApp2 e g main)
    return main.mvarId! :: gs

/-- Change the argument of a price goal, supplying pricing rules for
the differences at subterms. -/
scoped elab "fslide" " [" hs:term,* "]" a:fpArgs : tactic =>
  withMainContext do
    replaceMainGoal (← slide (← getMainGoal) (← hs.getElems.mapM elabRule) (← parseArgs a))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
