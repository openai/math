module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapGal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartVocab
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Joint liftability and bandwidth

For the membrane oscillator algebra. A family of orbitals is `ClearOn` if
evaluation lifts jointly and its members stay within a specified bandwidth.

`oclear` proves clarity and/or scalar liftability by compositional rules;
see `Util` for rules and usage. Implementation:

* Rules indexed by head symbol and arity (of map body for clarity and
  liftability); preliminary unification assigns function metavariables
  before matching type class instances such as the addition.
* Can additionally match a local rule up to composition. E.g. when `w` is
  jointly clear (tupled variables), to see `w t (s*t)` is jointly clear
  we try matching `w (?f x) (?g x)` with `w t (s*t)` and then prove liftability
  of the inner map.
* Also uses rules to discharge side conditions, in particular domain set
  membership. No backtracking after matching. See also the related `zread`
  tactic and matching strategy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]
variable {α A β B : Type}

/-- Integral formed by evaluation at each point in oscillator space. -/
def oint (μ : MeasureZ α) (f : α → Orbital) : Orbital :=
  fun y => ∫ᶻ x, f x y ∂μ

variable [Reps α A] [Reps β B] {p : ℝ} {s : Set α} {t : Set β}

structure ClearOn (p : ℝ) (f : α → Orbital) (s : Set α) : Prop where
  lifts : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)
  band : ∀ x ∈ s, Band p (f x)

abbrev Clear (p : ℝ) (f : α → Orbital) : Prop :=
  ClearOn p f Set.univ

variable {u : α → Orbital}

theorem ClearOn.comp {f : β → α} (h : ClearOn p u s) (l : LiftsOn f t)
    (m : Set.MapsTo f t s) : ClearOn p (fun y => u (f y)) t :=
  ⟨h.lifts.comp ((l.comp LiftsOn.id.fst (fun _ hx => hx.1)).pair LiftsOn.id.snd)
      (fun _ hx => ⟨m hx.1, trivial⟩),
    fun _ hx => h.band _ (m hx)⟩

theorem ClearOn.eval {f : α → Y} (h : ClearOn p u s) (l : LiftsOn f s) :
    LiftsOn (fun x => u x (f x)) s :=
  h.lifts.comp (.pair .id l) (fun _ hx => ⟨hx, trivial⟩)

theorem ClearOn.const {v : Orbital} (h : Band p v) : ClearOn p (fun _ => v) s :=
  ⟨h.lifts.comp LiftsOn.id.snd (fun _ _ => trivial), fun _ _ => h⟩

theorem ClearOn.widen {q : ℝ} (h : ClearOn p u s) (l : p ≤ q) :
    ClearOn q u s := ⟨h.lifts, fun _ hx => (h.band _ hx).mono l l⟩

theorem ClearOn.mono (h : ClearOn p u s) {t : Set α} (l : t ⊆ s) :
    ClearOn p u t := h.comp .id l

namespace OClear

theorem band {p : ℝ} {v : Orbital} (h : Clear p (fun _ : K => v)) :
    Band p v := h.band 0 trivial

theorem soft {v : Orbital} (h : Band p v) : SoftZ v := ⟨_, h⟩

universe u v
omit [Zoom] in
theorem memL {α : Type u} {β : Type v} {s : Set α} {t : Set β} {x : α × β}
    (h : x ∈ s ×ˢ t) : x.1 ∈ s := h.1

omit [Zoom] in
theorem memR {α : Type u} {β : Type v} {s : Set α} {t : Set β} {x : α × β}
    (h : x ∈ s ×ˢ t) : x.2 ∈ t := h.2

omit [Zoom] in
theorem memPair {α : Type u} {β : Type v} {s : Set α} {t : Set β} {x : α × β}
    (h : x.1 ∈ s) (k : x.2 ∈ t) : x ∈ s ×ˢ t := ⟨h, k⟩

omit [Zoom] in
theorem scalarEval {ι : Type} {f : α → ι → β} (h : LiftsOn f s) (i : ι) :
    LiftsOn (fun x => f x i) s := h.apply i

end OClear

end
end

namespace OClear
open Pack ZoomCalc
open Lean Meta Elab Tactic

public meta section

partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  let f := e.getAppFn
  if let .letE _ _ v b _ := f then return ← head (mkAppN (b.instantiate1 v) e.getAppArgs)
  if f.isMData then return ← head (mkAppN f.consumeMData e.getAppArgs)
  if f.isLambda then
    if e.isApp then return ← head e.headBeta
    return e.eta
  if e.isAppOfArity ``id 2 then return ← head e.appArg!
  if f.isConstOf ``Function.uncurry || f.isConstOf ``Function.comp then
    return ← head (← withDefault <| unfoldDefinition e)
  if (f.isConstOf ``Prod.fst || f.isConstOf ``Prod.snd) && e.getAppNumArgs ≥ 3 then
    let x ← head (e.getArg! 2)
    if x.isAppOfArity ``Prod.mk 4 then
      let y := x.getArg! (if f.isConstOf ``Prod.fst then 2 else 3)
      return ← head (mkAppN y (e.getAppArgs.extract 3))
    return mkAppN f (e.getAppArgs.set! 2 x)
  return e

inductive Goal where
  | scalar (α f : Expr)
  | clear (α p f : Expr)
  | band (p f : Expr)
  | soft
  | side

partial def classify (t : Expr) : MetaM Goal := do
  let t := t.headBeta.consumeMData
  if t.isAppOf ``SoftZ then return .soft
  if t.isAppOf ``Band || t.isAppOf ``Lifts || t.isAppOf ``Clear then
    return ← classify (← unfoldDefinition t)
  match_expr t with
  | LiftsOn α _ _ _ _ _ f _ => return .scalar α f
  | ClearOn _ α _ _ p f _ => return .clear α p f
  | PhaseBand _ _ _ _ _ _ _ _ _ _ _ _ p _ f => return .band p f
  | _ => return .side

structure Key where
  mode : Name
  fn : Name
  arity : Nat
  deriving BEq, Hashable, Inhabited

def key (mode : Name) (e : Expr) : Key :=
  let fn := match e.getAppFn with
  | .const n _ => n
  | .fvar i => i.name
  | _ => .anonymous
  ⟨mode, fn, e.getAppNumArgs⟩

def funKey (mode : Name) (α f : Expr) : MetaM Key :=
  withLocalDeclD `x α fun x => do
    return key mode (← head (mkApp f x))

def keyOf (t : Expr) : MetaM Key := do
  match ← classify t with
  | .scalar α f => funKey `scalar α f
  | .clear α _ f => funKey `clear α f
  | .band _ f => return key `clear (← head f)
  | _ => return key `side t.consumeMData

abbrev Table (α : Type) := Std.HashMap Key (List α)

initialize ext : SimpleScopedEnvExtension (Key × Name) (Table Name) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (k,n) => m.insert k (n :: m.getD k [])
  }

scoped syntax (name := oclear) &"oclear" (ppSpace (prio <|> ident))? : attr
attribute [macro oclear] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``oclear
  descr := "Rule to use directly to prove liftability or joint liftability and bandwidth"
  add := fun n _ kind => do
    let k ← MetaM.run' do
      forallTelescope (← getConstInfo n).type fun _ => keyOf
    unless (← getEnv).contains k.fn do
      throwError "oclear rule without fixed head symbol"
    ext.add (k,n) kind
}

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OClear
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OClear.match

def unify (p e : Expr) : MetaM Unit := do
  unless ← isDefEq p e do throwError "can't match {p} and {e}"

/-- Assign function variables before trying to match whole expressions (including
operator instances). -/
partial def pre (p e : Expr) : MetaM Unit := withIncRecDepth do
  let p ← instantiateMVars p
  if !p.hasExprMVar then return
  let p ← head p
  let e ← head e
  if let .mvar id := p.getAppFn then
    if let .app f a := p then
      let a ← head a
      if !a.isFVar || (← id.getDecl).lctx.contains a.fvarId! then
        if let .app g b := e then
          pre f g
          pre a b
          return
    discard <| isDefEq p e
  else if let .lam _ d b _ := p then
    if let .lam _ d' b' _ := e then
      if ← isDefEq d d' then
        withLocalDeclD `x d' fun x => pre (b.instantiate1 x) (b'.instantiate1 x)
    else
      let t ← whnf (← inferType e)
      if t.isForall then
        if ← isDefEq d t.bindingDomain! then
          withLocalDeclD `x t.bindingDomain! fun x => pre (b.instantiate1 x) (mkApp e x)
  else if p.isApp && key `fn p == key `fn e then
    let mut t ← inferType p.getAppFn
    for a in p.getAppArgs, b in e.getAppArgs do
      if t.isForall then
        unless t.binderInfo.isInstImplicit do pre a b
        t := t.bindingBody!
      else pre a b
  else discard <| isDefEq p e

structure Candidate where
  proof : Expr
  type : Expr
  params : Array (MVarId × BinderInfo)

def nf (t : Expr) : MetaM Expr := do
  let t := t.headBeta.consumeMData
  let t ← if t.isAppOf ``Lifts || t.isAppOf ``Clear then unfoldDefinition t else pure t
  unless t.isAppOf ``ClearOn || t.isAppOf ``LiftsOn do return t
  match ← classify t with
  | .scalar α f | .clear α _ f =>
    let f ← withLocalDeclD `x α fun x => do
      mkLambdaFVars #[x] (← head (mkApp f x))
    return mkApp2 t.appFn!.appFn! f t.appArg!
  | _ => return t

def mkCand (h : Expr) : MetaM Candidate := do
  let (xs, bi, t) ← forallMetaTelescope (← inferType h)
  return ⟨mkAppN h xs, ← nf t, (xs.map (·.mvarId!)).zip bi⟩

def Candidate.synth (c : Candidate) : MetaM Unit := do
  for (id, bi) in c.params do
    if bi.isInstImplicit && !(← id.isAssigned) then
      if let .some v ← trySynthInstance (← id.getType) then
        unify (mkMVar id) v

def Candidate.finish (c : Candidate) (t width : Expr) : MetaM Candidate := do
  pre c.type t
  unless ← isDefEq c.type t do
    c.synth
    unify c.type t
  c.synth
  for (id, bi) in c.params do
    if !(← id.isAssigned) then
      let ty ← instantiateMVars (← id.getType)
      if bi.isInstImplicit then throwError "needs instance {ty}"
      else if ty.isConstOf ``Real then unify (mkMVar id) width
  let holes ← getMVars c.proof
  for id in holes do
    unless c.params.any (·.1 == id) do throwError "unassigned auxiliary {mkMVar id}"
    unless ← isProp (← id.getType) do
      throwError "uninferred {mkMVar id}"
  return c

def Candidate.via (c : Candidate) (name : Name) (after : Nat := 0) :
    MetaM Candidate := do
  let b ← mkCand (← mkConstWithFreshMVarLevels name)
  let id := b.params[b.params.size - after - 1]!.1
  unify (← id.getType) c.type
  unless ← id.checkedAssign c.proof do throwError "assignment failed"
  return {b with params := c.params ++ b.params}

def Candidate.liftBand (c : Candidate) : MetaM Candidate := do
  if let .band .. ← classify c.type then c.via ``ClearOn.const else return c

def Candidate.widen (c : Candidate) (p : Expr) : MetaM Candidate := do
  let .clear _ q _ ← classify c.type | return c
  if ← isDefEq q p then return c
  c.via ``ClearOn.widen 1

/-- A map metavariable or tuple of map metavariables. -/
partial def tuple (α β : Expr) (depth : Nat := 8) : MetaM Expr := do
  if depth > 0 then
    match_expr ← withReducible <| whnf β with
    | Prod A B =>
      let l ← tuple α A (depth - 1)
      let r ← tuple α B (depth - 1)
      let x := mkBVar 0
      return mkLambda `x .default α
        (mkApp4 (mkConst ``Prod.mk [0,0]) A B (mkApp l x) (mkApp r x))
    | _ => pure ()
  mkFreshExprMVar (← mkArrow α β)

def comp (c : Candidate) (t : Expr) : MetaM Candidate := do
  let (α, f) ← match ← classify t with
    | .scalar α f | .clear α _ f => pure (α, f)
    | _ => throwError "not a map"
  -- offset of inner-map argument, counted from the end starting at one
  let (β, g, name, offset) ← match ← classify c.type with
    | .scalar β g => pure (β, g, ``LiftsOn.comp, 5)
    | .clear β _ g => pure (β, g, ``ClearOn.comp, 4)
    | _ => throwError "not composable"
  let h ← tuple α β
  withLocalDeclD `x α fun x => do
    let p := mkApp g (mkApp h x)
    let e := mkApp f x
    pre p e
    unify p e
  let c ← c.via name 2
  unify (mkMVar (c.params[c.params.size - offset]!.1)) h
  return c

structure Scope where
  facts : Table Expr := {}
  hints : Table Expr := {}
  width : Expr

def choose (t : Expr) (scope : Scope) (clear : Bool := false) :
    MetaM (Option Candidate) := do
  let k ← keyOf t
  let direct (c : Candidate) := do
    let c ← if clear then c.liftBand else pure c
    let c ← if clear then c.widen scope.width else pure c
    c.finish t scope.width
  for e in scope.hints.getD k [] ++ scope.facts.getD k [] do
    let c ← mkCand e
    try return some (← commitIfNoEx (direct c))
    catch err => trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OClear.match] "fact {e}: {err.toMessageData}"
    try
      let r ← commitIfNoEx (do direct (← comp c t))
      return some r
    catch err => trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OClear.match] "comp {e}: {err.toMessageData}"
  for n in (ext.getState (← getEnv)).getD k [] do
    try
      let c ← commitIfNoEx do direct (← mkCand (← mkConstWithFreshMVarLevels n))
      return some c
    catch err =>
      trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OClear] "rule {n}: {err.toMessageData}"
  return none

def memSet? (t : Expr) : Option Expr :=
  if t.isAppOfArity ``Membership.mem 5 then some (t.getArg! 3).headBeta.consumeMData
  else none

partial def add (facts : Table Expr) (h : Expr) : MetaM (Table Expr) := withIncRecDepth do
  let t ← instantiateMVars (← inferType h)
  if t.hasMVar then return facts
  let k ← forallTelescope t fun _ => keyOf
  let facts := facts.insert k (h :: facts.getD k [])
  if (memSet? t).any (·.isAppOf ``SProd.sprod) then
    try
      let facts ← add facts (← mkAppM ``memL #[h])
      add facts (← mkAppM ``memR #[h])
    catch _ => return facts
  else return facts

def step (s : Scope) (t : Expr) (g : Goal) : MetaM (Option Candidate) := do
  let via (n : Name) := observing? do
    let c ← mkCand (← mkConstWithFreshMVarLevels n)
    c.finish t s.width
  match g with
  | .clear .. => choose t s true
  | .scalar α f =>
    let (b, constant, identity) ← withLocalDeclD `x α fun x => do
      let b ← head (mkApp f x)
      return (b, !(b.containsFVar x.fvarId!), b == x)
    if identity then return ← via ``LiftsOn.id
    if constant then return ← via ``LiftsOn.const
    if let some r ← choose t s then return some r
    if b.isApp then
      if let some r ← via ``ClearOn.eval then return some r
      via ``scalarEval
    else if b.isLambda then via ``LiftsOn.pi
    else return none
  | .band .. => via ``band
  | .soft =>
    if let some r ← choose t s then return some r
    via ``soft
  | .side =>
    if let some a := memSet? t then
      if a.isAppOf ``Set.univ then return ← via ``Set.mem_univ
      if a.isAppOf ``SProd.sprod then return ← via ``memPair
    if let some r ← choose t s then return some r
    if t.isAppOf ``And then via ``And.intro
    else if t.isAppOf ``True then via ``True.intro
    else if t.isAppOf ``LE.le then via ``le_refl
    else return none

structure Work where
  cache : Std.HashMap Expr Expr := {}
  busy : Std.HashSet Expr := {}
  stuck : Array MVarId := #[]

partial def solve (s : Scope) (w : Work) (id : MVarId) : MetaM Work :=
  withIncRecDepth <| id.withContext do
    if ← id.isAssigned then return w
    let t := (← instantiateMVars (← id.getType)).headBeta.consumeMData
    let stuck := {w with stuck := w.stuck.push id}
    if t.hasExprMVar then return stuck
    let t ← nf t
    if let some v := w.cache[t]? then
      if ← id.checkedAssign v then return w
    if w.busy.contains t then return stuck
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OClear] "goal {t}"
    let w' := {w with busy := w.busy.insert t}
    let mut r := stuck
    if t.isForall || t.isAppOf ``Set.MapsTo then
      let (x, id') ← withDefault id.intro1P
      let facts ← id'.withContext <| add s.facts (mkFVar x)
      r ← solve {s with facts} w' id'
      r := {r with cache := w.cache}
    else
      let g ← classify t
      let s := match g with
        | .clear _ p _ | .band p _ => {s with width := p}
        | _ => s
      if let some c ← step s t g then
        unless ← id.checkedAssign c.proof do throwError "oclear assignment failed"
        r := w'
        for m in ← getMVars c.proof do
          r ← solve s r m
    return {r with cache := r.cache.insert t (mkMVar id), busy := w.busy}

/-- Use compositional rules for goals `ClearOn`, `LiftsOn`, `Band`, `SoftZ`.
See documentation in `Hart.Util`. -/
scoped syntax (name := tactic) "oclear" (ppSpace "(" &"width" " := " term ")")?
  (ppSpace &"only")? (ppSpace "[" term,* "]")? : tactic

@[tactic tactic] def eval : Tactic := fun stx => withMainContext do
  let `(tactic| oclear $[(width := $width)]? $[only%$o]? $[[$hs,*]]?) := stx | throwUnsupportedSyntax
  let w ← width.getDM `(0)
  let width ← instantiateMVars (← elabTermEnsuringType w (mkConst ``Real))
  let mut hints : Table Expr := {}
  if let some hs := hs then
    for h in hs.getElems.reverse do
      let h ← instantiateMVars (← elabTerm h none)
      if h.hasExprMVar then throwError "oclear: metavariable in hint {h} (use @ or lambda?)"
      hints ← add hints h
  let g ← getMainGoal
  let mut facts : Table Expr := {}
  if o.isNone then
    for d in ← getLCtx do
      if !d.isImplementationDetail then facts ← add facts d.toExpr
  let r ← withImplicit (solve {facts, hints, width} {} g)
  if !(← g.isAssigned) then throwError "oclear: no rule"
  replaceMainGoal (← r.stuck.toList.filterM fun i => return !(← i.isAssigned))

end
end OClear

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
