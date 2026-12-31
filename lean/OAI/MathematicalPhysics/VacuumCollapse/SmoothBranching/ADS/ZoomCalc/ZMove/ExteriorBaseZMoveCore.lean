module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.ExteriorBaseZReadCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Implementation of `zmove`

For usage, see `ZMove`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

set_option autoImplicit false

public section

open Lean Meta Elab Tactic

theorem arcPi [Zoom] {ι : Type} {A : ι → Type} [∀ i, Arcs (A i)]
    {f : K → ∀ i, A i} (h : ∀ i, Arc (fun t => f t i)) : Arc f := h

section
variable {m n X R A B : Type}

theorem arcMatrix [Zoom] [Arcs A] {f : K → Matrix m n A}
    (h : ∀ i, Arc (fun t => f t i)) : Arc f := h

theorem arcRow [Zoom] [Arcs A] {f : K → Matrix m n A}
    (h : Arc f) (i : m) : Arc (fun t => f t i) := h i

variable [Reps X R] [Reps A B] {s : Set X}

theorem liftMatrix {f : X → Matrix m n A} (h : ∀ i, LiftsOn (fun t => f t i) s) : LiftsOn f s :=
  LiftsOn.matrix fun i j => (h i).apply j

theorem liftRow {f : X → Matrix m n A} (h : LiftsOn f s) (i : m) :
    LiftsOn (fun t => f t i) s :=
  LiftsOn.pi fun j => h.entry i j

theorem liftRowFin {k : ℕ} {f : X → Matrix (Fin k) n A} {i : X → Fin k} (h : LiftsOn f s)
    (hi : LiftsOn i s) : LiftsOn (fun t => f t (i t)) s :=
  LiftsOn.index (LiftsOn.pi (liftRow h)) hi

end

meta section

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove.match

/-- Head normalization. No let-variable or abbreviation unfolding until later. -/
partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  let e ← ZRead.head e
  if (e.isAppOf ``Function.uncurry && e.getAppNumArgs ≥ 5) ||
      (e.isAppOf ``Function.comp && e.getAppNumArgs ≥ 6) ||
      (e.isAppOf ``id && e.getAppNumArgs ≥ 2) then
    head (← withDefault (unfoldDefinition e))
  else return e

/-- For tidier side goals, recursively β-reduce and cancel apparent pairs. -/
def tidy (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    if (e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd) && e.getAppNumArgs ≥ 3 then
      let p := e.getArg! 2
      if p.isAppOfArity ``Prod.mk 4 then
        let i := if e.isAppOf ``Prod.fst then 2 else 3
        return .visit (mkAppRange (p.getArg! i) 3 e.getAppNumArgs e.getAppArgs)
    return .done e)

/-! ## Rule indexing -/

inductive Kind where
  | lift | arc | hol
  deriving Inhabited, BEq

structure Space where
  ty : Expr
  aux : Expr  -- raw type (lift) or zoom instance
  inst : Expr -- unused for arc domain
  deriving Inhabited

structure Claim where
  kind : Kind
  A : Space
  B : Space
  f : Expr
  s : Expr
  deriving Inhabited

open Kind

def Claim.arc (z b i f : Expr) : Claim :=
  ⟨.arc, ⟨mkApp (mkConst ``K) z, z, z⟩, ⟨b, z, i⟩, f, mkApp (mkConst ``delta) z⟩

def Claim.type (g : Claim) : Expr :=
  let a := g.A
  let b := g.B
  match g.kind with
  | .lift => mkApp8 (mkConst ``LiftsOn) a.ty b.ty a.aux b.aux a.inst b.inst g.f g.s
  | .arc => mkApp4 (mkConst ``Arc) a.aux b.ty b.inst g.f
  | .hol => mkApp7 (mkConst ``Hol) a.aux a.ty b.ty a.inst b.inst g.f g.s

def Claim.body (g : Claim) (x : Expr) : MetaM Expr :=
  head (mkApp g.f x)

/-- Unification can infer a domain as a bare predicate. Restore its set type
so that rule matching at implicit transparency need not unfold `Set`. -/
private def wrapSet (a u : Expr) : Expr :=
  if u.isLambda then mkApp2 (mkConst ``Set.ofPred [.zero]) a u else u

/-- Recognize claims, also after unfolding abbreviations (e.g. joint
liftability). Quantifiers themselves are always expected syntactically. -/
partial def parse? (t : Expr) : MetaM (Option Claim) := withIncRecDepth <| withReducible do
  let t ← whnfCore t
  match_expr t with
  | LiftsOn a b r s i j f u => return some ⟨lift, ⟨a, r, i⟩, ⟨b, s, j⟩, f, wrapSet a u⟩
  | Arc z b i f => return some (.arc z b i f)
  | Arcs.arc z b i f => return some (.arc z b i f)
  | Hol z a b i j f u => return some ⟨hol, ⟨a, z, i⟩, ⟨b, z, j⟩, f, wrapSet a u⟩
  | _ =>
    if let some t ← unfoldDefinition? t then parse? t
    else return none

open ZRead (Key key?)

/-- Rule result flavor; `none` for unconditional rewrites. -/
abbrev Flavor := Option Kind

def ruleKey? (type : Expr) (rewrites : Bool) : MetaM (Option (Key × Flavor)) := do
  let lctx ← getLCtx
  let o ← forallTelescope type fun _ t => do
    if rewrites then
      if let some (_, e, _) := t.eq? then
        return (key? (← head e)).map (·, none)
    if let some g ← parse? t then
      withLocalDeclD `x g.A.ty fun x => do
        return (key? (← g.body x)).map (·, some g.kind)
    else return none
  return o.filter fun (k, _) => match k.head with
    | .var i => lctx.contains i
    | _ => true

def ruleKey (type : Expr) : MetaM (Key × Flavor) := do
  if let some k ← ruleKey? type true then return k
  throwError "expected rule with fixed head symbol, got:{indentExpr type}"

structure Hint where
  levels : Array Name
  e : Expr
  deriving Inhabited

inductive Source where
  | decl (n : Name)
  | hint (h : Hint)
  deriving Inhabited

def Source.proof : Source → MetaM Expr
  | .decl n => mkConstWithFreshMVarLevels n
  | .hint h => do
    let us ← h.levels.mapM fun _ => mkFreshLevelMVar
    return h.e.instantiateLevelParamsArray h.levels us

structure Entry where
  key : Key
  flavor : Flavor
  source : Source
  priority : Nat
  deriving Inhabited

abbrev Rules := Std.HashMap Key (List Entry)

def Rules.cons (rs : Rules) (e : Entry) : Rules :=
  rs.alter e.key fun o => some (e :: o.getD [])

initialize ext : SimpleScopedEnvExtension Entry Rules ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun rs e =>
      rs.alter e.key fun o =>
        some ((e :: o.getD []).mergeSort (fun a b => b.priority ≤ a.priority))
  }

/-- Register a rule for the `zmove` tactic. Prefer the local or scoped attribute.
See module `ZMove`. -/
scoped syntax (name := zmoveAttr) "zmove" (ppSpace prio)? : attr
attribute [macro zmoveAttr] Attributes.qualified

initialize Attributes.register {
  name := ``zmoveAttr
  descr := "lifting or arc rule"
  add := fun decl stx kind => do
    let priority ← getAttrParamOptPrio stx[1]
    let (key, flavor) ← MetaM.run' do ruleKey (← getConstInfo decl).type
    ext.add ⟨key, flavor, .decl decl, priority⟩ kind
}

/-- Like a grind hint: unresolved metavariables become rule parameters.
Mark the new class parameters for instance synthesis during matching. -/
def elabHint (stx : Term) : TermElabM Hint := withRef stx do
  let (levels, n, e) ← withNewMCtxDepth <| Term.withoutModifyingElabMetaStateWithInfo do
    modify fun s => { s with pendingMVars := [] }
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let r ← abstractMVars e
    return (r.paramNames, r.numMVars, r.expr)
  let lctx ← getLCtx
  if e.hasExprMVar || e.hasAnyFVar (fun i => !lctx.contains i) then
    throwError "could not generalize metavariables in hint"
  if n != 0 || !levels.isEmpty then
    withNewMCtxDepth <| Meta.check e
  return ⟨levels, ← mark n e⟩
where
  mark : Nat → Expr → MetaM Expr
    | n+1, .lam name t b _ => do
      let bi := if (← isClass? t).isSome then .instImplicit else .default
      withLocalDecl name bi t fun x => do
        mkLambdaFVars #[x] (← mark n (b.instantiate1 x))
    | _, e => return e

/-! ## Matching

Use the preprocessing and typeclass synthesis of `zread`: first match
non-instance arguments of application nodes; try synthesis; confirm
the result with defeq.
-/

open ZRead (pre Param params synth ground)

def unify (p t : Expr) : MetaM Unit := do
  unless ← isDefEq p t do throwError "can't match{indentExpr p}\nwith{indentExpr t}"

/-- One backward step. Goals here are propositions, always in the same
context and intended to be independent of each other. -/
structure Step where
  proof : Expr
  goals : Array MVarId := #[]
  deriving Inhabited

def step (proof : Expr) (ps : Array Param) : MetaM Step := do
  let mut goals := #[]
  for ⟨m, bi⟩ in ps do
    unless ← m.isAssigned do
      let t ← instantiateMVars (← m.getType)
      if bi.isInstImplicit || !(← isProp t) then
        throwError "couldn't infer {mkMVar m} : {t}"
      ground t
      goals := goals.push m
  let proof ← instantiateMVars proof
  for m in ← getMVarsNoDelayed proof do
    unless goals.contains m do throwError "unexpected unresolved argument {mkMVar m}"
  return { proof, goals }

def openRule (e : Expr) : MetaM (Expr × Expr × Array Param) := do
  let (xs, bis, t) ← forallMetaTelescope (← inferType e)
  return (e.beta xs, t, params xs bis)

def preBody (p t : Expr) : MetaM Unit := do
  -- Cheap heuristic rejection for coercions of unlike map types.
  if p.isAppOf ``DFunLike.coe && p.isApp && t.isAppOf ``DFunLike.coe && t.isApp then
    if let some n := (← whnf (p.getArg! 0)).getAppFn.constName? then
      if (← isInductive n) && !(← whnf (t.getArg! 0)).isAppOf n then
        throwError "different map types"
  pre p t

/-- Start matching a rewrite, possibly against just a prefix of the
application. -/
def rewrite (g : Claim) (e : Expr) (extra : Nat) : MetaM Step := do
  let (rhs, h) ← withLocalDeclD `x g.A.ty fun x => do
    let body ← g.body x
    let args := body.getBoundedAppArgs extra
    let t := body.getBoundedAppFn extra
    let (pr, r, ps) ← openRule e
    let some (_, lhs, rhs) := r.eq? | throwError "expected rewrite"
    let p ← head lhs
    preBody p t
    synth ps
    unify p t
    ground pr
    ground r
    let h ← withDefault <| args.foldlM mkCongrFun (← instantiateMVars pr)
    let b ← mkLambdaFVars #[x] (mkAppN (← instantiateMVars rhs) args)
    return (b, ← mkLambdaFVars #[x] h)
  withDefault do
    let eq ← mkFunExt h
    let motive := mkLambda `f .default (← mkArrow g.A.ty g.B.ty)
      ({ g with f := mkBVar 0 }.type)
    let m ← mkFreshExprMVar ({ g with f := rhs }.type)
    return { proof := ← mkEqMPR (← mkCongrArg motive eq) m, goals := #[m.mvarId!] }

def prod? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr ← withReducible (whnf e) with
  | Prod a b => return some (a, b)
  | _ => return none

def pair (a b x y : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) a b x y

def unifySpace (p g : Space) : MetaM Unit := do
  unify p.ty g.ty
  unify p.aux g.aux
  unify p.inst g.inst

def direct (g p : Claim) (proof : Expr) (ps : Array Param) : MetaM Step := do
  let pairArg := (← prod? p.A.ty).isSome
  unifySpace p.A g.A
  unify p.s g.s
  let go x := do
    let body ← p.body x
    let body ← if pairArg then do tidy body else pure body
    preBody body (← g.body x)
  if pairArg then
    let some (a, b) ← prod? p.A.ty | throwError "expected pair"
    withLocalDeclD `x a fun x =>
      withLocalDeclD `y b fun y => go (pair a b x y)
  else
    withLocalDeclD `x g.A.ty go
  pre p.B.ty g.B.ty
  synth ps
  unifySpace p.B g.B
  withLocalDeclD `x g.A.ty fun x => do unify (← p.body x) (← g.body x)
  ground p.type
  step proof ps

/-- Build a tuple pattern for composition. Split precisely input
components used by the rule through further explicit projections. -/
def projects (x : Expr) (body : Expr) (revPath : List Name) : Bool :=
  (body.find? fun e =>
    e.getAppNumArgs ≥ 3 &&
    (e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd) &&
    along (e.getArg! 2) revPath).isSome
where
  along (e : Expr) : List Name → Bool
    | [] => e == x
    | n :: ns => e.isAppOfArity n 3 && along (e.getArg! 2) ns

/-- In the family case, the first input is the parameter and we plug in
the identity there. `x` is a temporary variable (for computing the split
shape only); not in local context. -/
partial def tuple (dom x body out : Expr) (path : List Name) (family := false) :
    MetaM Expr := withIncRecDepth do
  if let some (a, b) ← prod? out then
    if family || projects x body path then
      let t := mkBVar 0
      let f ← if family then pure t
              else do pure (mkApp (← tuple dom x body a (``Prod.fst :: path)) t)
      let g := mkApp (← tuple dom x body b (``Prod.snd :: path)) t
      return mkLambda `t .default dom (pair a b f g)
  mkFreshExprMVar (← mkArrow dom out)

/-- Parameters for family domains: plug in the goal region for remaining
set variables on the parameter space. -/
def fillSets (ps : Array Param) (dom goal : Expr) : MetaM Unit := do
  let set ← inferType goal
  let d ← instantiateMVars dom
  for ⟨m, _⟩ in ps do
    if !(← m.isAssigned) && (d.find? (· == mkMVar m)).isSome then
      let t ← instantiateMVars (← m.getType)
      if !t.hasExprMVar && (← isDefEq t set) then unify (mkMVar m) goal

/-- Compose a lift or holomorphic rule with an unknown map. -/
def compose (g p : Claim) (proof : Expr) (ps : Array Param) (family : Option Expr) :
    MetaM Step := do
  if let some t := family then unify t g.A.ty
  if p.kind == hol then unify p.A.aux g.A.aux
  let (x, b) ← withLocalDeclD `x p.A.ty fun x => do
    return (x, ← tidy (← p.body x))
  let k ← tuple g.A.ty x b p.A.ty [] family.isSome
  withLocalDeclD `x g.A.ty fun x => do
    preBody (← tidy (← p.body (mkApp k x))) (← g.body x)
  pre p.B.ty g.B.ty
  synth ps
  unifySpace p.B g.B
  withLocalDeclD `x g.A.ty fun x => do
    unify (← p.body (mkApp k x)) (← g.body x)
  if family.isSome then fillSets ps p.s g.s
  ground k
  ground p.type

  let mid ← mkFreshExprMVar ({ g with B := p.A, f := k }.type)
  let mem ← mkFreshExprMVar (mkApp5 (mkConst ``Set.MapsTo [.zero, .zero]) g.A.ty p.A.ty k g.s p.s)
  let a := g.A
  let b := p.A
  let c := p.B
  let app :=
    if p.kind == hol then
      mkAppN (mkConst ``Hol.arc)
        #[a.aux, b.ty, c.ty, b.inst, c.inst, p.s, p.f, k, proof, mid, mem]
    else
      mkAppN (mkConst ``LiftsOn.comp)
        #[a.ty, a.aux, b.ty, b.aux, c.ty, c.aux, a.inst, b.inst, c.inst,
          g.s, p.s, k, p.f, proof, mid, mem]
  step app (ps ++ #[⟨mid.mvarId!, .default⟩, ⟨mem.mvarId!, .default⟩])

def attempt (label : String) (x : MetaM Step) : MetaM (Option Step) := do
  try
    return some (← commitIfNoEx x)
  catch ex =>
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove.match] "{label}: {ex.toMessageData}"
    return none

def moving? (g : Claim) (e : Expr) : MetaM (Option Step) := do
  let (pr, t, ps) ← openRule e
  let some p ← parse? t | throwError "not a zmove rule: {t}"
  if p.kind == g.kind then
    if let some step ← attempt "direct" (direct g p pr ps) then return some step
  if (p.kind == hol && g.kind == arc) || (p.kind == lift && g.kind == lift && !p.A.ty.isMVar) then
    if let some (a, _) ← prod? p.A.ty then
      if a.isMVar then
        if let some step ← attempt "family" (compose g p pr ps (some a)) then return some step
    attempt "compose" (compose g p pr ps none)
  else return none

/-! ## Rule selection -/

def fromRule? (g : Claim) (flavor : Flavor) (source : Source) (extra := 0) :
    MetaM (Option Step) := do
  let e ← source.proof
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove.match] "trying {e}"
  let result ←
    if flavor.isSome then moving? g e
    else attempt "rewrite" (rewrite g e extra)
  if result.isSome then trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove] "using {e}"
  return result

def relevant (g : Claim) : Flavor → Bool
  | none => true
  | some hol => g.kind == arc
  | some k => k == g.kind

def constant (g : Claim) (b : Expr) : Step :=
  let proof :=
    if g.kind == arc then mkApp4 (mkConst ``Arc.const) g.B.aux g.B.ty g.B.inst b
    else mkApp8 (mkConst ``LiftsOn.const) g.A.ty g.A.aux g.B.ty g.B.aux g.A.inst g.B.inst g.s b
  { proof }

/-- Common and otherwise fairly expensive terminal case: the map is
made entirely of pairs and projections of the input. Read off the `Reps`
instances from the input. -/
def rewire? (g : Claim) (x body : Expr) : MetaM (Option Expr) := do
  if g.kind != lift then return none
  let some (target, proof) := build 8 body | return none
  -- space matches at root; internally, pair types by construction,
  -- representation instances split syntactically
  observing? do
    unifySpace target g.B
    return proof
where
  pack (b c : Space) : Space :=
    let prod := mkConst ``Prod [.zero, .zero]
    ⟨mkApp2 prod b.ty c.ty, mkApp2 prod b.aux c.aux,
      mkApp6 (mkConst ``instRepsProd) b.ty b.aux c.ty c.aux b.inst c.inst⟩
  unpack (a : Space) : Option (Space × Space) := Id.run do
    if a.inst.isAppOfArity ``instRepsProd 6 then
      let v := a.inst.getAppArgs
      return some (⟨v[0]!, v[1]!, v[4]!⟩, ⟨v[2]!, v[3]!, v[5]!⟩)
    return none
  lemmaOf (n : Name) (b c : Space) : Expr :=
    let a := g.A
    mkAppN (mkConst n) #[a.ty, a.aux, b.ty, b.aux, c.ty, c.aux, a.inst, b.inst, c.inst, g.s]
  fn (e : Expr) := mkLambda `x .default g.A.ty (e.abstract #[x])
  build : Nat → Expr → Option (Space × Expr)
    | 0, _ => none
    | n+1, e => do
      if e == x then
        return (g.A, mkApp4 (mkConst ``LiftsOn.id) g.A.ty g.A.aux g.A.inst g.s)
      if e.isAppOfArity ``Prod.mk 4 then
        let l := e.getArg! 2
        let r := e.getArg! 3
        let (b, h) ← build n l
        let (c, k) ← build n r
        return (pack b c, mkApp4 (lemmaOf ``LiftsOn.pair b c) (fn l) (fn r) h k)
      let fst := e.isAppOfArity ``Prod.fst 3
      guard (fst || e.isAppOfArity ``Prod.snd 3)
      let p := e.getArg! 2
      let (s, h) ← build n p
      let (b, c) ← unpack s
      let n := if fst then ``LiftsOn.fst else ``LiftsOn.snd
      return (if fst then b else c, mkApp2 (lemmaOf n b c) (fn p) h)

def array? (g : Claim) : MetaM (Option Step) := do
  let b ← withReducible (whnf g.B.ty)
  let n ←
    if b.isForall then pure (if g.kind == arc then ``arcPi else ``LiftsOn.pi)
    else if b.isAppOf ``Matrix then pure (if g.kind == arc then ``arcMatrix else ``liftMatrix)
    else return none
  fromRule? g g.kind (.decl n)

/-- Eliminate the final argument via a fixed index (or finitary
indexing for lifts). -/
def index? (g : Claim) : MetaM (Option Step) := do
  let n? ← withLocalDeclD `x g.A.ty fun x => do
    let .app f a ← g.body x | return none
    let fixed := !(← head a).hasAnyFVar (· == x.fvarId!)
    if !fixed then
      if g.kind != lift then return none
      unless (← withReducible (whnf (← inferType a))).isAppOf ``Fin do return none
    let mat ← ZRead.isMatrix (← inferType f)
    if !fixed then return some (if mat then ``liftRowFin else ``LiftsOn.index)
    if g.kind == arc then return some (if mat then ``arcRow else ``Arc.apply)
    return some (if mat then ``liftRow else ``LiftsOn.apply)
  let some n := n? | return none
  fromRule? g g.kind (.decl n)

def longer (rs : Rules) (g : Claim) (k : Key) : Bool :=
  rs.any fun l es => l.arity > k.arity && l.head == k.head &&
    es.any (fun e => relevant g e.flavor)

def unfoldClaim? (g : Claim) : MetaM (Option Claim) :=
  withLocalDeclD `x g.A.ty fun x => do
    if let some e ← ZRead.unfold? (← g.body x) then
      return some {g with f := ← mkLambdaFVars #[x] e}
    return none

def assign (m : MVarId) (proof : Expr) : MetaM Unit := do
  if ← m.isAssignedOrDelayedAssigned then throwError "unexpected assignment (zmove)"
  unless ← m.checkedAssign proof do throwError "couldn't assign proof (zmove)"

/-- Priority order:
1. constants, identity, tuple shortcut;
2. exact key; then prefix rewrite;
3. shorter rule, eliminating one or more indices;
4. if a longer rule might apply or function literal, try introducing an index;
5. unfold let/abbreviation.

Step 3 only commits if it reaches an actual rule (constants included).
Recursive calls in this step only try steps 1–3.
-/
partial def choose? (rs : Rules) (g : Claim) (bound : Option Nat := none) :
    MetaM (Option Step) := withIncRecDepth do
  checkSystem "zmove choose"
  let (x, b) ← withLocalDeclD `x g.A.ty fun x => do return (x, ← g.body x)
  if !b.hasAnyFVar (· == x.fvarId!) then return some (constant g b)
  if let some proof ← rewire? g x b then return some { proof }
  if b == x then
    let n := if g.kind == arc then ``Arc.id else ``LiftsOn.id
    return ← fromRule? g g.kind (.decl n)

  if let some k := key? b then
    if bound.any (k.arity ≥ ·) then return none
    for j in [:(if bound.isSome then 1 else k.arity+1)] do
      for e in rs.getD {k with arity := k.arity - j} [] do
        if relevant g e.flavor && (bound.isNone || e.flavor.isSome) &&
             (j == 0 || e.flavor.isNone) then
          if let some s ← fromRule? g e.flavor e.source j then return some s

    if k.arity > 0 then
      let result ← commitWhenSome? do
        let some s ← index? g | return none
        let some m := s.goals[0]? | throwError "expected array goal"
        let some p ← parse? (← instantiateMVars (← m.getType)) | throwError "expected array goal"
        let some t ← choose? rs p (some k.arity)
          | trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove] "no rule at array prefix"; return none
        assign m t.proof
        return some ⟨← instantiateMVars s.proof, t.goals ++ s.goals.extract 1⟩
      if result.isSome then return result
    if bound.isNone && (b.isLambda || longer rs g k) then
      if let some s ← array? g then return some s

  if bound.isNone then
    if let some g ← unfoldClaim? g then return ← choose? rs g
  return none

/-! ## Proof construction -/

structure Context where
  rules : Rules
  lctx : LocalContext
  insts : LocalInstances
  xs : Array Expr := #[]
  path : List Expr := []

structure CacheKey where
  last : Option Expr -- contexts extended by fresh variables
  type : Expr
  deriving BEq, Hashable

structure State where
  cache : Std.HashMap CacheKey Expr := {}
  goals : Array MVarId := #[]

abbrev M := StateRefT State MetaM

def Context.extend (c : Context) (xs : Array Expr) : MetaM Context := do
  if xs.isEmpty then return c
  let mut rs := c.rules
  for x in xs do
    if let some (k, f) ← ruleKey? (← inferType x) false then
      rs := rs.cons ⟨k, f, .hint ⟨#[], x⟩, 0⟩
  return { c with rules := rs, xs := c.xs ++ xs }

def emit (c : Context) (t : Expr) : M Expr := do
  if c.path.isEmpty then throwError "zmove: no matching rule for{indentExpr t}"
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove] "emitting goal: {t}"
  let t ← instantiateMVars (← mkForallFVars c.xs t)
  ground t
  let e ← mkFreshExprMVarAt c.lctx c.insts t .syntheticOpaque
  modify fun s => { s with goals := s.goals.push e.mvarId! }
  return mkAppN e c.xs

partial def solve (c : Context) (t : Expr) : M Expr :=
    withIncRecDepth do
  let t ← tidy (← instantiateMVars t)
  ground t
  let key : CacheKey := ⟨c.xs.back?, t⟩
  if let some pr := (← get).cache[key]? then return pr
  let proof ← forallTelescope t fun xs t => do
    match ← parse? t with
    | none =>
      let c := { c with xs := c.xs ++ xs }
      mkLambdaFVars xs (← emit c t)
    | some g =>
      let c ← c.extend xs
      let pr ← withTraceNode `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove (fun _ => return m!"goal {t}") do
        if g.kind == hol then
          let t ← withDefault <| unfoldDefinition g.type
          return ← solve c t
        if c.path.contains t then throwError "zmove: rule loop at{indentExpr t}"
        let some step ← choose? c.rules g | emit c t
        for m in step.goals do
          assign m (← solve { c with path := t :: c.path } (← m.getType))
        instantiateMVars step.proof
      mkLambdaFVars xs pr
  modify fun s => { s with cache := s.cache.insert key proof }
  return proof

def solveGoal (type : Expr) (hints : Array Hint) : MetaM (Expr × List MVarId) :=
    withTransparency .implicit do
  let mut rules := ext.getState (← getEnv)
  for h in hints.reverse do
    let t ← instantiateMVars (← inferType h.e)
    ground t
    let (k, f) ← ruleKey t
    rules := rules.cons ⟨k, f, .hint h, 0⟩
  let c : Context := { rules, lctx := ← getLCtx, insts := ← getLocalInstances }
  let (pr, s) ← (solve c type).run {}
  let pr ← instantiateMVars pr
  for m in ← getMVarsNoDelayed pr do
    unless s.goals.contains m do throwError "zmove: unresolved metavariable {mkMVar m}"
  return (pr, s.goals.toList)

/-- Prove `LiftsOn`, `Arc` and `Hol` by composition. May leave remaining goals,
e.g. domains. -/
scoped syntax "zmove" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| zmove $[[$hs,*]]?) => withMainContext do
  let hints ← hs.mapM fun hs => hs.getElems.mapM fun h => do elabHint h
  let g ← getMainGoal
  let (pr, gs) ← solveGoal (← g.getType) (hints.getD #[])
  assign g pr
  replaceMainGoal gs

/-! ## A small helper on domain goals -/

namespace Side

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove.Side

/-- Expose product-set membership at the head. -/
partial def atom (t : Expr) : MetaM Expr := withIncRecDepth do
  let t ← whnfCore t
  if t.isAppOf ``Set.MapsTo then
    return ← atom (← withDefault (unfoldDefinition t))
  match_expr t with
  | Membership.mem _ _ inst s x =>
    if inst.isAppOfArity ``Set.instMembership 1 then
      -- Preserve the `Set.ofPred` head for the match below.
      let s ← withReducibleAndInstances (whnf s)
      match_expr s with
      | Set.ofPred _ f => return ← atom (mkApp f x)
      | _ =>
        if s.isAppOf ``Set.prod || s.isAppOf ``Set.preimage ||
            s.isAppOf ``Set.univ || s.isAppOf ``Set.inter then
          let s' ← withDefault (unfoldDefinition s)
          return ← atom (mkApp2 (t.getBoundedAppFn 2) s' x)
    return t
  | _ => return t

structure Fact where
  key : Option Key
  levels : Array Name
  type : Expr
  proof : Expr

partial def collect (us : Array Name) (xs : Array Expr) (t pr : Expr) (fs : List Fact) :
    MetaM (List Fact) := withIncRecDepth do
  checkSystem "zside collect"
  let t ← atom t
  if let .forallE n d b bi := t then
    withLocalDecl n bi d fun x => collect us (xs.push x) (b.instantiate1 x) (mkApp pr x) fs
  else if t.isAppOfArity ``And 2 then
    let p := t.getArg! 0
    let q := t.getArg! 1
    let fs ← collect us xs q (mkApp3 (mkConst ``And.right) p q pr) fs
    collect us xs p (mkApp3 (mkConst ``And.left) p q pr) fs
  else
    return ⟨key? t, us, ← mkForallFVars xs t, ← mkLambdaFVars xs pr⟩ :: fs

def find (fs : List Fact) (t : Expr) : MetaM Step := do
  let k := key? t
  for f in fs do
    if f.key == k then
      try
        let s ← commitIfNoEx do
          let us ← f.levels.mapM fun _ => mkFreshLevelMVar
          let ty := f.type.instantiateLevelParamsArray f.levels us
          let (xs, bis, p) ← forallMetaTelescope ty
          let ps := params xs bis
          pre p t
          synth ps
          unify p t
          let proof := f.proof.instantiateLevelParamsArray f.levels us
          step (proof.beta xs) ps
        trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove.Side] "matched rule: {f.type}"
        return s
      catch ex => trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove.Side] "mismatch: {ex.toMessageData}"
  throwError "zside: no rule for{indentExpr t}"

partial def close (fs : List Fact) (path : List Expr) (t : Expr) : MetaM Expr :=
    withIncRecDepth do
  checkSystem "zside close"
  let t ← atom (← instantiateMVars t)
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove.Side] "goal: {t}"
  if t.isConstOf ``True then return mkConst ``True.intro
  if let .forallE n d b bi := t then
    return ← withLocalDecl n bi d fun x => do
      let fs ← if ← isProp d then collect #[] #[] d x fs else pure fs
      mkLambdaFVars #[x] (← close fs path (b.instantiate1 x))
  if t.isAppOfArity ``And 2 then
    let p := t.getArg! 0
    let q := t.getArg! 1
    return mkApp4 (mkConst ``And.intro) p q (← close fs path p) (← close fs path q)
  if path.contains t then throwError "zside: loop at{indentExpr t}"
  let s ← find fs t
  for m in s.goals do assign m (← close fs (t :: path) (← m.getType))
  instantiateMVars s.proof

def prove (t : Expr) (hints : Array Hint) : MetaM Expr := withTransparency .implicit do
  ground t
  unless ← isProp t do throwError "zside: not a proposition"
  let mut fs := []
  for h in hints.reverse do
    let t ← instantiateMVars (← inferType h.e)
    ground t
    unless ← isProp t do throwError "zside: expected proof"
    fs ← collect h.levels #[] t h.e fs
  let e ← close fs [] t
  ground e
  return e

/-- Close a side goal by simple backward chaining with explicit facts
and rules, breaking down product-set membership. See `ZMove`. -/
scoped syntax "zside" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| zside $[[$hs,*]]?) => withMainContext do
  let hints ← hs.mapM fun hs => hs.getElems.mapM fun h => do elabHint h
  let g ← getMainGoal
  assign g (← prove (← g.getType) (hints.getD #[]))
  replaceMainGoal []

end Side

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
