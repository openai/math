module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartUtil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Automation for orbital estimates

Monomial bookkeeping tactic `oest`; see `Scale` for documentation and rules.
Computes, for a K-valued expression, an upper scale under the given growth budget.
Additionally tracks a little-oh flag. Use with estimates in the same style, as
compositional rules to estimate terms, e.g., Sobolev norms of orbital sums.

* Tries to reduce to monomials in the atoms of the target RHS, e.g., `δ * sob l u`.
  Keeps factors sorted so e.g. two terms both bounded by that can easily be added.
  Residual scalar goals, e.g. for a more complicated RHS, may be handled by hand
  or using a general solver like `kgrow`.
* Some rules can work with binders (e.g. `∑ i ∈ s, ...`); see `BoundVia` below.
* Handles side conditions via the `oclear` tactic machinery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

open ZoomCalc Ultra

@[expose] public section

variable [Zoom]

/-- For estimating by a bound uniform in a parameter. -/
def BoundVia {α : Type} (x : K) (p : α → Prop) (f : α → K) : Prop :=
  x = 0 ∨ ∃ i, p i ∧ x ≲ₖ f i

namespace OEst
open scoped ZoomCalc.KGrow

def Est (b : Budget) (small : Bool) (x y : K) : Prop :=
  if small then x ≺ₖ₀[b] y else x ≲ₖ[b] y

variable {b : Budget} {i j : Bool} {x y z t : K}

theorem estBound (h : Est b i x y) : x ≲ₖ[b] y := by
  cases i
  · exact h
  exact KLittle.bound h

theorem estVia {α : Type} {p : α → Prop} {f : α → K}
    (h : BoundVia x p f) (l : ∀ i' : α, p i' → Est b i (f i') y) : Est b i x y := by
  rcases h with rfl | ⟨a,ha,h⟩
  · cases i
    · exact KBound.zero
    exact KLittle.zero
  cases i
  · exact h.up.trans (l a ha)
  exact h.up.trans_little (l a ha)

theorem estTrans (h : Est b i x y) (k : Est b j y z) : Est b (i || j) x z := by
  cases i
  · cases j
    · exact KBound.trans h k
    exact KBound.trans_little h k
  exact KLittle.trans_bound h (estBound k)

theorem estRight (h : Est b i x y) (k : y ≲ₖ[b] z) : Est b i x z := by
  cases i <;> exact estTrans (j := false) h k

theorem estAdd (h : Est b i x z) (k : Est b j y z) : Est b (i && j) (x + y) z := by
  cases i
  · exact KBound.add h (estBound k)
  cases j
  · exact KBound.add (estBound h) k
  exact KLittle.add h k

theorem estJoin (h : Est b i x z) (k : Est b j y t) :
    Est b (i && j) (x + y) (|z| + |t|) := by
  apply estAdd (estRight h _) (estRight k _) <;> kgrow []

theorem estZero (h : Est b i x 0) : x ≺ₖ₀[b] y :=
  (estBound h).trans_little KLittle.zero

theorem estMul {u : K} (h : Est b i x z) (k : Est b j y t) (e : z * t = u) :
    Est b (i || j) (x * y) u := by
  subst u
  cases i
  · cases j
    · exact KBound.mul h k
    rw [mul_comm, mul_comm z]
    exact KLittle.mul_bound k h
  exact KLittle.mul_bound h (estBound k)

/- Product merge and the RHS target normalization -/

theorem mergeOneL (x : K) : 1 * x = x := one_mul _
theorem mergeOneR (x : K) : x * 1 = x := mul_one _
theorem mergeZeroL (x : K) : 0 * x = 0 := zero_mul _
theorem mergeZeroR (x : K) : x * 0 = 0 := mul_zero _
theorem mergeStopL (x y : K) : x * y = x * y := rfl
theorem mergeStopR (x y : K) : x * y = y * x := mul_comm _ _

theorem mergeStepL (e : y * z = t) : (x * y) * z = x * t := by
  rw [mul_assoc, e]
theorem mergeStepR (e : y * z = t) : y * (x * z) = x * t := by
  rw [mul_left_comm, e]

theorem rhsMul {u : K} (h : z ≲ₖ[b] x) (k : t ≲ₖ[b] y) (e : z * t = u) :
    u ≲ₖ[b] x * y := e ▸ h.mul k

theorem rhsAbs (h : y ≲ₖ[b] x) : y ≲ₖ[b] |x| := by kgrow [h]

theorem rhsSq (h : y ≲ₖ[b] x * x) : y ≲ₖ[b] x ^ 2 := by rwa [pow_two]

/- Some wrappers to specify argument order. -/

theorem castUp (h : x ≲ₖ y) : x ≲ₖ[b] y := h.up

/-- The instances on K used to construct expressions. -/
noncomputable def operations :
    K × K × (K → K → K) × (K → K → K) × (K → K) × (K → K) :=
  (0, 1, (· * ·), (· + ·), abs, (· ^ 2))

end OEst

end

namespace OEst
open Lean Meta Elab Tactic

meta section

private def app (z : Expr) (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp (mkConst n) z) args

/-! Knobs shared during a run. -/

structure Setup where
  zoom : Expr
  budget : Expr
  zero : Expr
  one : Expr
  mul : Expr
  add : Expr
  abs : Expr
  sq : Expr

def Setup.call (s : Setup) (n : Name) (args : Array Expr := #[]) : Expr :=
  app s.zoom n (#[s.budget] ++ args)

def setup (zoom budget : Expr) : MetaM Setup := do
  let mut e ← withDefault <| unfoldDefinition (app zoom ``operations #[])
  let mut xs := #[]
  for _ in [:5] do
    xs := xs.push e.appFn!.appArg!.eta
    e := e.appArg!
  return ⟨zoom,budget,xs[0]!,xs[1]!,xs[2]!,xs[3]!,xs[4]!,e⟩

/-! A scale under construction, with its factors. -/

structure Scale where
  value : Expr
  /-- Sorted list; none means the zero scale. -/
  factors : Option (List (Nat × Expr))

def oneScale (s : Setup) : Scale := ⟨s.one, some []⟩
def zeroScale (s : Setup) : Scale := ⟨s.zero, none⟩
def factor (x : Expr) (i : Nat := 0) : Scale := ⟨x, some [(i, x)]⟩

def prepend (s : Setup) (i : Nat) (x : Expr) (rest : Scale) : Scale :=
  ⟨mkApp2 s.mul x rest.value, rest.factors.map ((i,x) :: ·)⟩

partial def merge (s : Setup) (a b : Scale) : MetaM (Scale × Expr) :=
  withIncRecDepth do
    let x := a.value
    let y := b.value
    let f := app s.zoom
    match a.factors, b.factors with
    | none, _ => return (a, f ``mergeZeroL #[y])
    | _, none => return (b, f ``mergeZeroR #[x])
    | some [], _ => return (b, f ``mergeOneL #[y])
    | _, some [] => return (a, f ``mergeOneR #[x])
    | some ((i,l) :: ls), some ((j,r) :: rs) =>
      if i ≤ j then
        if ls.isEmpty then return (prepend s i l b, f ``mergeStopL #[x,y])
        let (d,p) ← merge s ⟨x.appArg!, some ls⟩ b
        return (prepend s i l d, f ``mergeStepL #[l,x.appArg!,y,d.value,p])
      if rs.isEmpty then return (prepend s j r a, f ``mergeStopR #[x,y])
      let (d,p) ← merge s a ⟨y.appArg!, some rs⟩
      return (prepend s j r d, f ``mergeStepR #[r,x,y.appArg!,d.value,p])

def same (x y : Expr) : MetaM Bool := do
  if x == y then return true
  if OClear.key .anonymous x != OClear.key .anonymous y then return false
  isDefEq x y

/-! Normalize the target, remembering factors as stopping points. -/

abbrev Stops := List Scale

def stop? (stops : Stops) (x : Expr) : MetaM (Option Scale) :=
  stops.findM? fun a => same x a.value

def targetMul (s : Setup) (x y : Expr) (l r : Scale × Expr) : MetaM (Scale × Expr) := do
  let (d,p) ← merge s l.1 r.1
  return (d, s.call ``rhsMul #[x,y,l.1.value,r.1.value,d.value,l.2,r.2,p])

partial def target (s : Setup) (x : Expr) : StateRefT Stops MetaM (Scale × Expr) :=
  withIncRecDepth do
    let x ← OClear.head x
    if x.isAppOfArity ``HMul.hMul 6 then
      let y := x.appFn!.appArg!
      let z := x.appArg!
      if ← same x.appFn!.appFn! s.mul then
        return ← targetMul s y z (← target s y) (← target s z)

    if x.isApp then
      if ← same x.appFn! s.abs then
        let (d,p) ← target s x.appArg!
        return (d, s.call ``rhsAbs #[x.appArg!,d.value,p])
    -- expand literal squares of K only
    if x.isAppOfArity ``HPow.hPow 6 then
      let y := x.appFn!.appArg!
      if ← isDefEq (← inferType y) (app s.zoom ``K #[]) then
        let yy := (mkApp s.sq y).headBeta
        if ← same x.appArg! yy.appArg! <&&> same x.appFn!.appFn! yy.appFn!.appFn! then
          let l ← target s y
          let (d,p) ← targetMul s y y l l
          return (d, s.call ``rhsSq #[y,d.value,p])
    let refl := s.call ``KBound.refl #[x]
    if ← same x s.one then return (oneScale s, refl)
    if ← same x s.zero then return (zeroScale s, refl)
    let ts ← get
    if let some a ← stop? ts x then return (a, refl)
    let a := factor x (ts.length + 1)
    set (a :: ts)
    return (a,refl)

/-! Combine upper estimates, trying to coalesce like scales. -/

structure Upper where
  x : Expr
  scale : Scale
  small : Bool
  proof : Expr

def refl (s : Setup) (a : Scale) : Upper :=
  ⟨a.value,a,false,s.call ``KBound.refl #[a.value]⟩
def Upper.bool (a : Upper) := toExpr a.small
def Upper.val (a : Upper) := a.scale.value

def anyScale (s : Setup) (a : Upper) (t : Scale) : Upper :=
  ⟨a.x,t,true,s.call ``estZero #[a.bool,a.x,t.value,a.proof]⟩

def times (s : Setup) (a b : Upper) : MetaM Upper := do
  let (d,p) ← merge s a.scale b.scale
  let q := s.call ``estMul #[a.bool,b.bool,a.x,b.x,a.val,b.val,d.value,a.proof,b.proof,p]
  return ⟨mkApp2 s.mul a.x b.x,d,a.small || b.small,q⟩

def plus (s : Setup) (stops : Stops) (l r : Upper) : MetaM Upper := do
  let a := if l.scale.factors.isNone then anyScale s l r.scale else l
  let b := if r.scale.factors.isNone then anyScale s r a.scale else r
  let x := mkApp2 s.add a.x b.x
  let i := a.small && b.small
  if ← same a.val b.val then
    let p := s.call ``estAdd #[a.bool,b.bool,a.x,b.x,a.val,a.proof,b.proof]
    return ⟨x,a.scale,i,p⟩
  let y := mkApp2 s.add (mkApp s.abs a.val) (mkApp s.abs b.val)
  let d := (← stop? stops y).getD (factor y)
  let p := s.call ``estJoin #[a.bool,b.bool,a.x,b.x,a.val,b.val,a.proof,b.proof]
  return ⟨x,d,i,p⟩

def before (s : Setup) (a : Upper) (x : Expr) (small : Bool) (p : Expr) : Upper :=
  ⟨x,a.scale,small || a.small,
    s.call ``estTrans #[toExpr small,a.bool,x,a.x,a.val,p,a.proof]⟩

/-! Rules -/

inductive Kind where
  | bound | little | strict | same
  deriving BEq

inductive Output where
  | direct (kind : Kind) (budget y : Expr)
  | via (α pred f : Expr)

def parse (type : Expr) : Option (Expr × Expr × Output) := do
  match_expr (meta := false) type.headBeta.consumeMData with
  | KBound z b x y => return (z,x,.direct .bound b y)
  | KLittle z b x y => return (z,x,.direct .little b y)
  | KStrict z b x y => return (z,x,.direct .strict b y)
  | KSame z b x y => return (z,x,.direct .same b y)
  | BoundVia z α x pred f => return (z,x,.via α pred f)
  | _ => none

/-- Key is head of expression plus (for global rules) sometimes a second symbol;
for example, the operation under a norm. -/
def key (x : Expr) (extra : Name := .anonymous) := OClear.key extra x

def extra (x : Expr) : MetaM Name := do
  if !x.isApp then return .anonymous
  return (← OClear.head x.appArg!).getAppFn.constName?.getD .anonymous

initialize ext : SimpleScopedEnvExtension (OClear.Key × Name) (OClear.Table Name) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (k,n) => m.insert k (n :: m.getD k [])
  }

scoped syntax (name := oest) &"oest" (ppSpace (prio <|> ident))? : attr
attribute [macro oest] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``oest
  descr := "Rule for estimating upper scales in the zoom field"
  add := fun n _ kind => do
    let k ← MetaM.run' do
      forallTelescope (← getConstInfo n).type fun _ t => do
        let some (_,x,_) := parse t | throwError "not an estimate"
        let x ← OClear.head x
        return key x (← extra x)
    ext.add (k,n) kind
}

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OEst
initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OEst.match

inductive Match where
  | direct (small : Bool) (value proof : Expr)
  | via (α pred f proof : Expr)

structure Config where
  s : Setup
  stops : Stops
  hints : OClear.Table Expr
  scope : OClear.Scope

def matching (c : Config) (x h : Expr) : MetaM Match := do
  let a ← OClear.mkCand h
  let some (z,lhs,out) := parse a.type | throwError "not an oest rule"
  OClear.unify z c.s.zoom
  let mut upgrade := false
  if let .direct _ b _ := out then
    if !(← isDefEq b c.s.budget) then
      OClear.unify b (mkConst ``Budget.base)
      upgrade := true
  let _ ← OClear.Candidate.finish {a with type := lhs} x c.scope.width
  let some (_,_,out) := parse (← instantiateMVars a.type) | throwError "not an oest rule"
  let h := a.proof
  match out with
  | .via α p f =>
    if α.hasMVar || p.hasMVar || f.hasMVar then throwError "metavariable in bound"
    return .via α p f h
  | .direct k b y =>
    if y.hasMVar then throwError "metavariable in bound"
    let use := fun n => app c.s.zoom n #[b,x,y,h]
    let h := if k == .same then use ``KSame.bound else h
    if upgrade then
      let h := match k with
      | .little => use ``KLittle.bound
      | .strict => use ``KStrict.bound
      | _ => h
      return .direct false y (c.s.call ``castUp #[x,y,h])
    if k == .strict then return .direct true y (use ``KStrict.little)
    return .direct (k == .little) y h

def rule? (c : Config) (x : Expr) : MetaM (Option Match) := do
  for h in c.hints.getD (key x) [] do
    try return some (← commitIfNoEx (matching c x h))
    catch e => trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OEst.match] "hint {h}: {e.toMessageData}"
  let table := ext.getState (← getEnv)
  let ks := ([key x (← extra x), key x] : List _).eraseDups
  for k in ks do
    for n in table.getD k [] do
      try return some (← commitIfNoEx do matching c x (← mkConstWithFreshMVarLevels n))
      catch e => trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OEst.match] "rule {n}: {e.toMessageData}"
  return none

structure State where
  cache : Std.HashMap Expr Upper := {}
  busy : Std.HashSet Expr := {}
  side : OClear.Work := {}

abbrev M := StateRefT State MetaM

def sides (c : Config) (h : Expr) : M Unit := do
  for m in ← getMVars h do
    let st ← get
    set {st with side := ← OClear.solve c.scope st.side m}

partial def estimate (c : Config) (x : Expr) : M Upper := withIncRecDepth do
  let x ← OClear.head x
  let s ← get
  if let some e := s.cache[x]? then return e
  if s.busy.contains x then throwError "oest rule loop at {x}"
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OEst] "estimating {x}"
  set {s with busy := s.busy.insert x}
  let e ← go x
  modify fun t => {t with busy := s.busy, cache := t.cache.insert x e}
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.OEst] "scale of {x}: {e.val} (little={e.small})"
  return e
where
  go (x : Expr) : M Upper := do
    let s := c.s
    if let some a ← stop? c.stops x then return refl s a
    if ← same x s.one then return refl s (oneScale s)
    if ← same x s.zero then return refl s (zeroScale s)
    match ← rule? c x with
    | none =>
      if x.getAppNumArgs ≥ 2 then
        let f := x.appFn!.appFn!
        let y := x.appFn!.appArg!
        let z := x.appArg!
        if ← same f s.mul then return ← times s (← estimate c y) (← estimate c z)
        if ← same f s.add then return ← plus s c.stops (← estimate c y) (← estimate c z)
      return refl s (factor x)
    | some (.direct i y h) =>
      sides c h
      return before s (← estimate c y) x i h
    | some (.via α p f h) =>
      sides c h
      let st ← get
      withLocalDeclD `a α fun a => withLocalDeclD `ha (mkApp p a).headBeta fun ha => do
        let scope := {c.scope with facts := ← OClear.add c.scope.facts ha}
        let e ← estimate {c with scope} (mkApp f a)
        if e.val.containsFVar a.fvarId! || e.val.containsFVar ha.fvarId! then
          throwError "dependent scale in {x}: {e.val} (need uniform estimates)"
        let q ← mkLambdaFVars #[a,ha] e.proof
        modify fun t => {st with side := {st.side with stuck := t.side.stuck}}
        let proof := s.call ``estVia #[e.bool,x,e.val,α,p,f,h,q]
        return {e with x, proof}

def closeEstimate (s : Setup) (a : Upper) (k : Kind) (y : Expr) (d : Scale)
    (p : Expr) : MetaM Expr := do
  let wantSmall := k != Kind.bound
  let a := if a.scale.factors.isNone then anyScale s a d else a
  let small := wantSmall && !a.small
  let h ← if !small && (← same a.val d.value) then pure p
    else mkFreshExprSyntheticOpaqueMVar
          (s.call (if small then ``KLittle else ``KBound) #[a.val,y])
  let r := s.call ``estTrans #[a.bool,toExpr small,a.x,a.val,y,a.proof,h]
  if k == .strict then
    let nz ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Ne #[y,s.zero])
    return s.call ``KLittle.strict #[a.x,y,r,nz]
  if wantSmall || !a.small then return r
  return s.call ``KLittle.bound #[a.x,y,r]

def run (t width : Expr) (onlyMode : Bool) (hs : Array Expr) : MetaM Expr := do
  if t.hasMVar || width.hasMVar then throwError "metavariable in goal or width"
  let some (z,x,.direct k b y) := parse t | throwError "expected scale bound"
  if k == .same then throwError "expected a directed estimate"
  let s ← setup z b
  let ((d,p),stops) ← (target s y).run []
  let mut scope : OClear.Scope := {width}
  if !onlyMode then
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        scope := {scope with facts := ← OClear.add scope.facts d.toExpr}
  let mut hints : OClear.Table Expr := {}
  for h in hs.reverse do
    let t ← instantiateMVars (← inferType h)
    if h.hasMVar || t.hasMVar then throwError "metavariable in oest hint {h}"
    scope := {scope with hints := ← OClear.add scope.hints h}
    let k? ← forallTelescope t fun _ t => do
      if let some (_,lhs,_) := parse t then return some (key (← OClear.head lhs))
      return none
    if let some k := k? then hints := hints.insert k (h :: hints.getD k [])
  let (a,_) ← (estimate {s,stops,hints,scope} x).run {}
  closeEstimate s a k y d p

/-- Monomial scale estimates; see `Hart.Scale`. -/
scoped syntax (name := tactic) "oest" (ppSpace "(" &"width" " := " term ")")?
  (ppSpace &"only")? (ppSpace "[" term,* "]")? : tactic

@[tactic tactic] public def eval : Tactic := fun stx => withMainContext do
  let `(tactic| oest $[(width := $w)]? $[only%$o]? $[[$hs,*]]?) := stx
    | throwUnsupportedSyntax
  let w ← elabTermEnsuringType (← w.getDM `(0)) (mkConst ``Real)
  let hs ← (hs.map (·.getElems) |>.getD #[]).mapM fun h => do
    instantiateMVars (← elabTerm h none)
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let p ← withImplicit (run t (← instantiateMVars w) o.isSome hs)
  unless ← g.checkedAssign p do throwError "oest assignment failed"
  replaceMainGoal (← getMVarsNoDelayed p).toList

end
end OEst

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
