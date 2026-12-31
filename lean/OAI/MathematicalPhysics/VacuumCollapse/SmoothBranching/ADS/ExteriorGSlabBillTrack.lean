module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# A calculator for directional derivatives
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Ext.G.Slab.Bill
open scoped Extensions.Matrix
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {E F G H : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Smooth map takes tangent vector at x to tangent vector at y. -/
structure Track (f : E → F) (x v : E) (y d : F) : Prop where
  smooth : SmoothNear f x
  val : f x = y
  slope : fderiv ℝ f x v = d

/-- A marker for derivatives to expand via `bill_diff`. -/
abbrev step (f : E → F) (x v : E) := fderiv ℝ f x v

theorem Track.step_eq {f : E → F} {x v} {y d} (h : Track f x v y d) :
    step f x v = d := h.slope
variable {x v : E}
variable {f f' : E → F} {y y' w w' : F}
variable {g : E → G} {z u : G}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.SmoothNear.track (hf : SmoothNear f x) (v : E) :
    Track f x v (f x) (fderiv ℝ f x v) := ⟨hf, rfl, rfl⟩

namespace Track

theorem change (h : Track f x v y w) (hy : y = y') (hw : w = w') : Track f x v y' w' :=
  hy ▸ hw ▸ h

theorem id : Track (fun t => t) x v x v :=
  ⟨.of_contDiff contDiff_id, rfl, by simp⟩

theorem const : Track (fun _ => y) x v y 0 :=
  ⟨.of_contDiff contDiff_const, rfl, by simp⟩

theorem thenApply {g : F → G} (h : Track f x v y w) (k : Track g y w z u) :
    Track (fun t => g (f t)) x v z u := by
  rcases h with ⟨hf,rfl,rfl⟩
  rcases k with ⟨hg,rfl,rfl⟩
  exact ⟨hg.comp hf,rfl, congrArg (fun l : E →L[ℝ] G => l v)
    (fderiv_comp _ hg.differentiableAt hf.differentiableAt)⟩

theorem clm (h : Track f x v y w) (L : F →L[ℝ] G) :
    Track (fun t => L (f t)) x v (L y) (L w) :=
  h.thenApply ⟨.of_contDiff L.contDiff,rfl,by rw [L.fderiv]⟩

theorem pair (h : Track f x v y w) (k : Track g x v z u) :
    Track (fun t => (f t, g t)) x v (y,z) (w,u) := by
  rcases h with ⟨hf,rfl,rfl⟩
  rcases k with ⟨hg,rfl,rfl⟩
  refine ⟨(Eventually.and hf hg).mono fun _ h => h.1.prodMk h.2, rfl, ?_⟩
  rw [(hf.differentiableAt.hasFDerivAt.prodMk hg.differentiableAt.hasFDerivAt).fderiv]
  rfl

theorem add (h : Track f x v y w) (k : Track f' x v y' w') :
    Track (fun t => f t + f' t) x v (y+y') (w+w') :=
  (h.pair k).clm (ContinuousLinearMap.fst ℝ F F + .snd ..)

theorem sub (h : Track f x v y w) (k : Track f' x v y' w') :
    Track (fun t => f t - f' t) x v (y-y') (w-w') :=
  (h.pair k).clm (ContinuousLinearMap.fst ℝ F F - .snd ..)

theorem neg (h : Track f x v y w) :
    Track (fun t => -f t) x v (-y) (-w) :=
  h.clm (-ContinuousLinearMap.id ℝ F)

theorem app {L : E → F →L[ℝ] G} {M N : F →L[ℝ] G}
    (h : Track L x v M N) (k : Track f x v y w) :
    Track (fun t => L t (f t)) x v (M y) (N y + M w) := by
  rcases h with ⟨ha,rfl,rfl⟩
  rcases k with ⟨hf,rfl,rfl⟩
  refine ⟨(Eventually.and ha hf).mono fun _ h => h.1.clm_apply h.2, rfl, ?_⟩
  rw [fderiv_clm_apply ha.differentiableAt hf.differentiableAt, add_comm]
  rfl

theorem bilin (h : Track f x v y w) (k : Track g x v z u) (L : F →L[ℝ] G →L[ℝ] H) :
    Track (fun t => L (f t) (g t)) x v (L y z) (L w z + L y u) :=
  (h.clm L).app k

variable {a a' : E → ℝ} {b b' c c' : ℝ}

theorem smul (h : Track a x v b c) (k : Track f x v y w) :
    Track (fun t => a t • f t) x v (b • y) (c • y + b • w) :=
  h.bilin k (.lsmul ℝ ℝ)

theorem mul (h : Track a x v b c) (k : Track a' x v b' c') :
    Track (fun t => a t * a' t) x v (b*b') (c*b' + b*c') :=
  h.smul k

private theorem unary (h : Track a x v b c)
    {k : ℝ → ℝ} {d : ℝ} (s : SmoothNear k b) (hd : HasDerivAt k d b) :
    Track (fun t => k (a t)) x v (k b) (c * d) := by
  apply h.thenApply
  refine ⟨s,rfl,?_⟩
  rw [hd.hasFDerivAt.fderiv]
  rfl

theorem pow (h : Track a x v b c) (n : ℕ) :
    Track (fun t => a t ^ n) x v (b ^ n) (c * (n * b ^ (n-1))) :=
  h.unary (.of_contDiff (contDiff_id.pow n)) (hasDerivAt_pow n _)

theorem sqrt (h : Track a x v b c) (ne : b ≠ 0) :
    Track (fun t => Real.sqrt (a t)) x v (Real.sqrt b) (c * (1 / (2*Real.sqrt b))) :=
  h.unary ((eventually_ne_nhds ne).mono fun _ hn => contDiffAt_id.sqrt hn)
    (Real.hasDerivAt_sqrt ne)

theorem recip (h : Track a x v b c) (ne : b ≠ 0) :
    Track (fun t => (a t)⁻¹) x v b⁻¹ (c * (-(b⁻¹ * b⁻¹))) :=
  h.unary ((eventually_ne_nhds ne).mono fun _ hn => contDiffAt_inv ℝ hn)
    (by
      have h := (hasDerivAt_id b).inv ne
      simp [sq, div_eq_mul_inv] at h
      exact h)

theorem div (h : Track a x v b c) (k : Track a' x v b' c') (ne : b' ≠ 0) :
    Track (fun t => a t / a' t) x v (b / b') (c/b' - b/b' * (c'/b')) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (k.recip ne)).change rfl (by ring)

theorem div_const (h : Track a x v b c) (d : ℝ) :
    Track (fun t => a t / d) x v (b / d) (c / d) := by
  simp only [div_eq_mul_inv]
  simpa only [mul_zero, add_zero] using h.mul (const (y := d⁻¹))

theorem fst {p : E → F × G} {z u : F × G} (h : Track p x v z u) :
    Track (fun t => (p t).1) x v z.1 u.1 :=
  h.clm (.fst ..)

theorem snd {p : E → F × G} {z u : F × G} (h : Track p x v z u) :
    Track (fun t => (p t).2) x v z.2 u.2 :=
  h.clm (.snd ..)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pi {f : E → ι → F} {y w : ι → F}
    (h : ∀ i, Track (fun t => f t i) x v (y i) (w i)) :
    Track f x v y w := by
  have s := Cal.SmoothNear.pi (f := f) |>.mpr (fun i => (h i).smooth)
  refine ⟨s, funext fun i => (h i).val, funext fun i => ?_⟩
  rw [s.fderiv_pi, (h i).slope]

theorem eval {f : E → ι → F} {y w : ι → F} (i : ι) (h : Track f x v y w) :
    Track (fun t => f t i) x v (y i) (w i) :=
  h.clm (.proj i)

theorem row {f : E → Matrix ι κ F} {y w : Matrix ι κ F} (i : ι) (h : Track f x v y w) :
    Track (fun t => f t i) x v (y i) (w i) :=
  eval (f := fun t i => f t i) i h

theorem mat {f : E → ι → κ → F} {y w : ι → κ → F} (h : Track f x v y w) :
    Track (fun t => Matrix.of (f t)) x v (Matrix.of y) (Matrix.of w) := h

theorem sum {f : E → ι → F} {y w : ι → F}
    (h : Track f x v y w) (s : Finset ι) :
    Track (fun t => ∑ i ∈ s, f t i) x v (∑ i ∈ s, y i) (∑ i ∈ s, w i) := by
  simpa only [sum_apply, ContinuousLinearMap.proj_apply] using
    h.clm (∑ i ∈ s, ContinuousLinearMap.proj i)

end Track

end Ext.G.Slab.Bill
end
end

namespace Ext.G.Slab.Bill.Calculator
open Cal (SmoothNear)

meta section

open Lean Meta

/-! This uses keyed higher-order rule matching similar to `Tactic.Smooth`,
also synthesizing output fields bottom-up. -/

structure Request where
  spaces : Array Expr
  f : Expr
  x : Expr
  v : Expr
  deriving BEq, Hashable

structure Pattern where
  spaces : Array Expr
  f : Expr
  x : Expr
  more : Option (Expr × Expr × Expr)

def parse? (t : Expr) : Option Pattern :=
  let t := t.consumeMData
  let a := t.getAppArgs
  if t.isAppOfArity ``Track 11 then
    some ⟨a.extract 0 6, a[6]!, a[7]!, some (a[8]!, a[9]!, a[10]!)⟩
  else if t.isAppOfArity ``SmoothNear 8 then
    some ⟨#[a[3]!, a[0]!, a[4]!, a[5]!, a[1]!, a[2]!], a[6]!, a[7]!, none⟩
  else none

structure Tracked where
  val : Expr
  slope : Expr
  proof : Expr

def Request.sn (r : Request) : Expr :=
  let s := r.spaces
  mkAppN (mkConst ``SmoothNear) #[s[1]!, s[4]!, s[5]!, s[0]!, s[2]!, s[3]!, r.f, r.x]

def Request.ofSmooth (r : Request) (p : Expr) : MetaM Tracked := do
  let proof := mkAppN (mkConst ``SmoothNear.track) (r.spaces ++ #[r.x, r.f, p, r.v])
  let args := (← inferType proof).getAppArgs
  return ⟨args[9]!, args[10]!, proof⟩

def Request.use (r : Request) (result : Tracked) (proj : Name) : Expr :=
  mkAppN (mkConst proj)
    (r.spaces ++ #[r.f, r.x, r.v, result.val, result.slope, result.proof])

partial def head (e : Expr) : Expr :=
  let f := e.getAppFn
  let args := e.getAppArgs
  match f with
  | .lam .. => if !args.isEmpty then head (f.beta args) else e
  | .mdata _ f => head (mkAppN f args)
  | .letE _ _ v b _ => head (mkAppN (b.instantiate1 v) args)
  | _ => e

def body (f : Expr) : Expr :=
  -- Works also during indexing, when f may have loose bvars.
  head (mkApp (f.liftLooseBVars 0 1) (.bvar 0))

abbrev Key := Name × Nat

def key (e : Expr) : Key :=
  let n :=
    match e.getAppFn with
    | .const n _ => n
    | .fvar id => id.name
    | _ => .anonymous
  (n,e.getAppNumArgs)

abbrev Index := Std.HashMap Key (Array Expr)

def insert (j : Index) (rule : Expr) (required := true) : MetaM Index := do
  let t ← instantiateMVars (← inferType rule)
  if !t.hasMVar then
    if let some p := parse? t.getForallBody then
      let k := key (body p.f)
      return j.insert k ((j.getD k #[]).push rule)
  if required then throwError "not a calculator rule: {rule}" else return j

def defaults : List Name :=
  [``Track.add, ``Track.sub, ``Track.neg, ``Track.pair, ``Track.fst, ``Track.snd, ``Track.mat,
   ``Track.sum, ``Track.smul, ``Track.mul, ``Track.pow, ``Track.recip, ``Track.div_const, ``Track.div,
   ``Track.sqrt, ``Track.clm, ``Track.app, ``SmoothNear.fderiv_right]

initialize hintExt : SimpleScopedEnvExtension Name (List Name) ←
  registerSimpleScopedEnvExtension {
    initial := []
    addEntry := fun s n => n :: s
  }

scoped syntax (name := bill_rule) &"bill_rule" (ppSpace (prio <|> ident))? : attr
attribute [macro bill_rule] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``bill_rule
  descr := "add a hint to bill_track and bill_diff (use public, non universe-polymorphic rules)"
  add := fun decl _ kind => do
    unless (← getConstInfo decl).levelParams.isEmpty do
      throwError "polymorphic bill rule"
    hintExt.add decl kind
}

def mkIndex (extras : Array Expr) : MetaM Index := do
  let mut j : Index := {}
  for e in extras do j ← insert j e
  for id in (← getLCtx).getFVarIds.reverse do
    unless (← id.getDecl).isImplementationDetail do j ← insert j (.fvar id) false
  for n in defaults do j ← insert j (mkConst n)
  for n in hintExt.getState (← getEnv) do j ← insert j (mkConst n)
  return j

def pieces (e : Expr) (n : Nat) : Array Expr :=
  (e.getBoundedAppArgs n).push (e.getBoundedAppFn n)

structure Match where
  holes : Array MVarId
  proof : Expr
  pat : Pattern

def tryMatch (r : Request) (e : Expr) (rule : Expr) (n : Nat) : MetaM Match := do
  let (args, bis, t) ← forallMetaTelescope (← instantiateMVars (← inferType rule))
  let some pat := parse? t | failure
  let pp := pieces (body pat.f) n
  let qq := pieces e n
  guard (pp.size == qq.size)
  for p in pp, q in qq do
    guard (!q.hasLooseBVars || p.hasLooseBVars)
  let synth : MetaM Unit := do
    for a in args, bi in bis do
      let m := a.mvarId!
      if bi.isInstImplicit && !(← m.isAssigned) then m.withContext do
        let t ← instantiateMVars (← m.getType)
        if !t.hasMVar then
          if let .some v ← trySynthInstance t then m.assign v
  let unify (p q : Expr) : MetaM Unit := do
    unless ← isDefEq p q do
      synth
      guard (← isDefEq p q)

  for p in pat.spaces, q in r.spaces do unify p q
  withLocalDeclD `x r.spaces[0]! fun x =>
    for p in pp, q in qq do unify (p.instantiate1 x) (q.instantiate1 x)
  unify pat.x r.x
  if let some (v,_,_) := pat.more then unify v r.v
  synth
  let mut holes := #[]
  for a in args, bi in bis do
    let m := a.mvarId!
    unless ← m.isAssigned do
      guard (!bi.isInstImplicit)
      if ← isProp (← m.getType) then holes := holes.push m
  return ⟨holes, mkAppN rule args, pat⟩

def findMatch (r : Request) (idx : Index) : MetaM (Option Match) := do
  let e := body r.f
  let special (name : Name) (n : Nat) := observing? (tryMatch r e (mkConst name) n)
  if !e.hasLooseBVars then return ← special ``Track.const 0
  if e.isBVar then return ← special ``Track.id 0
  for rule in idx.getD (key e) #[] do
    if let some m ← observing? <| tryMatch r e rule e.getAppNumArgs then return some m
  match e with
  | .lam .. => special ``Track.pi 0
  | .app f arg =>
    if !arg.hasLooseBVars then
      let row ← withLocalDeclD `x r.spaces[0]! fun x => do
        return (← whnf (← inferType (f.instantiate1 x))).isAppOf ``Matrix
      special (if row then ``Track.row else ``Track.eval) 1
    else if !f.hasLooseBVars && !(head arg).isBVar then special ``Track.thenApply 1
    else pure none
  | _ => pure none

structure State where
  cache : Std.HashMap Request (Option Tracked) := {}
  holes : Array MVarId := #[]

def leaveHole (t : Expr) : StateT State MetaM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar t
  modify fun s => {s with holes := s.holes.push m.mvarId!}
  return m

def Pattern.request (p : Pattern) : MetaM Request := do
  let v ← match p.more with
    | some (v,_,_) => pure v
    | none => mkNumeral p.spaces[0]! 0
  return ⟨p.spaces,p.f,p.x,v⟩

mutual
partial def solve (idx : Index) (r : Request) :
    StateT State MetaM Tracked := mapMetaM withIncRecDepth do
  if r.sn.hasMVar || r.v.hasMVar then throwError "calculator: unresolved metavariables"
  if let some k := (← get).cache[r]? then
    if let some s := k then return s else throwError "recursion at {r.f}"
  modify fun s => {s with cache := s.cache.insert r none}
  let build : StateT State MetaM Tracked := do
    let some m ← findMatch r idx | r.ofSmooth (← leaveHole r.sn)
    for hole in m.holes do
      unless (← hole.isAssigned) || (← hole.isDelayedAssigned) do
        hole.assign (← solveType idx (← instantiateMVars (← hole.getType)))
    if let some (_,y,d) := m.pat.more then
      return ⟨← instantiateMVars y, ← instantiateMVars d, m.proof⟩
    else r.ofSmooth m.proof
  let result ← build
  if result.val.hasMVar || result.slope.hasMVar then
    throwError "calculator: undetermined outputs"
  modify fun s => {s with cache := s.cache.insert r (some result)}
  return result

partial def solveType (idx : Index) (t : Expr) : StateT State MetaM Expr := do
  if let some p := parse? t then
    let r ← p.request
    let s ← solve idx r
    if let some (_,y,d) := p.more then
      unless (← isDefEq y s.val) && (← isDefEq d s.slope) do
        throwError "output unification at {t}"
      return s.proof
    return r.use s ``Track.smooth
  if let .forallE n a b bi := t then
    if (parse? b.getForallBody).isSome then
      if a.hasMVar then throwError "calculator: unresolved binder type"
      let cache := (← get).cache
      return ← withLocalDecl (← mkFreshUserName n) bi a fun x => do
        let p ← solveType idx (b.instantiate1 x)
        modify fun s => {s with cache}
        mkLambdaFVars #[x] p
  if t.hasMVar then throwError "calculator: unresolved dependencies for side goal {t}"
  leaveHole t
end

open Elab Tactic

def extraRule (stx : Term) : TacticM Expr := do
  let e ←
    if let some e ← Term.resolveId? stx (withInfo := true) then
      pure (if let .const n _ := e then mkConst n else e)
    else instantiateMVars (← elabTerm stx none)
  if e.hasMVar then throwError "calculator: supply lemma without metavariables"
  -- No universe polymorphism.
  if let .const n [] := e then
    if !(← getConstInfo n).levelParams.isEmpty then
      throwError "calculator: instantiate universes in extra rule"
  return e

def solveGoal (idx : Index) (p : Pattern) : StateT State MetaM Expr := do
  let r ← p.request
  let s ← solve idx r
  if let some (_,y,d) := p.more then
    let eq (a b : Expr) : StateT State MetaM Expr := do
      if ← isDefEq a b then mkEqRefl a else leaveHole (← mkEq a b)
    return mkAppN (mkConst ``Track.change)
      (r.spaces ++ #[r.x,r.v,r.f,s.val,y,s.slope,d,s.proof,← eq s.val y,← eq s.slope d])
  return r.use s ``Track.smooth

/-- Build a `Track` or `SmoothNear` proof by decomposing the function.
Optional rules, then local hypotheses, then builtins, then generic decompositions.

A rule concludes in `Track` or `SmoothNear`; matches on the input data (function,
point, optionally vector). Regularity alone gives a fallback tracking statement
with default output. Side conditions (such as nonvanishing) are returned. The
target value and tangent in a Track goal are addressed by equality goals if necessary.

Use on ground goals with ordinary lemmas, not for dependent or recursive tactics.
Rules should be fully determined by input matching and (where needed) synthesis
of outputs from earlier Track premises; termination is up to the user.
-/
scoped syntax &"bill_track" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| bill_track $[[$extras,*]]?) => withMainContext do
    let stxs := if let some e := extras then e.getElems else #[]
    let idx ← mkIndex (← stxs.mapM extraRule)
    liftMetaTactic fun goal => withTransparency .implicit do
      let t ← instantiateMVars (← goal.getType)
      if t.hasMVar then throwError "calculator: goal must not have metavariables"
      let some p := parse? t | throwError "calculator: not a Track or SmoothNear goal"
      let (prf,s) ← solveGoal idx p {}
      goal.assign prf
      return s.holes.toList

/-- Try to construct a proof of `e = ...`, expanding each outermost step. -/
partial def rewrite? (idx : Index) (e : Expr) :
    StateT State MetaM (Option Expr) := mapMetaM withIncRecDepth do
  if e.isAppOfArity ``step 9 then
    let a := e.getAppArgs
    let r : Request := ⟨a.extract 0 6, a[6]!, a[7]!, a[8]!⟩
    let s ← solve idx r
    return some (r.use s ``Track.step_eq)
  if (e.find? (·.isConstOf ``step)).isNone then return none
  match e with
  | .mdata _ e => rewrite? idx e
  | .lam n a b bi =>
    let cache := (← get).cache
    withLocalDecl n bi a fun x => do
      let body? ← rewrite? idx (b.instantiate1 x)
      modify fun s => {s with cache}
      let some prf := body? | return none
      return some (← mkFunExt (← mkLambdaFVars #[x] prf))
  | .app f a =>
    match ← rewrite? idx f, ← rewrite? idx a with
    | some p, some q => return some (← mkCongr p q)
    | some p, none => return some (← mkCongrFun p a)
    | none, some q => return some (← mkCongrArg f q)
    | none, none => return none
  | _ => return none

/-- Rewrite the target at calls to `step` using the directional calculator.
Intended for scalar equations (e.g. containing sums); crosses lambdas and
application, but not intended for dependent types. -/
scoped syntax &"bill_diff" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| bill_diff $[[$extras,*]]?) => withMainContext do
    let stxs := if let some e := extras then e.getElems else #[]
    let idx ← mkIndex (← stxs.mapM extraRule)
    liftMetaTactic fun goal => withTransparency .implicit do
      let t ← instantiateMVars (← goal.getType)
      if t.hasMVar then throwError "calculator: goal must not have metavariables"
      let (prf?,s) ← rewrite? idx (← Core.betaReduce t) {}
      let some prf := prf? | throwError "no step found"
      let some (_,_,rhs) := (← inferType prf).eq? | throwError "expected Eq"
      let g ← goal.replaceTargetEq (← Core.betaReduce (← instantiateMVars rhs)) prf
      return g :: s.holes.toList
end
end Ext.G.Slab.Bill.Calculator

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
