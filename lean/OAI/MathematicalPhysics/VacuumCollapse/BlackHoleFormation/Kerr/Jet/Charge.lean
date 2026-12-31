module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Tactic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Charge.ChargeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.RelGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse.Parser
public meta import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.RelGrow
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Norm-growth tactic

`charge [h₁, h₂, ...]`: solve a growth estimate by arithmetic (as in
`SmoothBranching.Ultra.Grow` and `Ultra.Price`), automatically generating
facts for expressions built with vector operations. Examples at end of file.

Especially for estimates with a couple operations more than in the basic
lemmas. The core arithmetic isn't cheap, so use in moderation! For simple
goals prefer lemmas or lighter tactics like `ugrow`.

* Explicit hints like `linarith only`, no other context.
* Handles `≲`, `≺`, `≺₀`, `≐`, `Ev` of comparisons of reals, etc.
  Also `≲{b}` at top level (as in `relgrow`).
  For the arithmetic see `Ultra.Grow`. We use the stronger `aprice` engine
  (also knows log/exp, nat and integer arithmetic, more exponentiation, more
  exact comparisons). No `price_rule`s here. Hints should likewise be
  growth statements or arithmetic facts (not vector equalities;
  try e.g. `congrArg norm h`).
* Adds norm bounds on expressions using the operations of `Jet.Parser`
  (see `Jet.Tactic`).
  That includes `@[jet_rule]` operations and looking through `@[jet_def]`.
  Also uses facts from `vgrow`, often stronger (e.g. norm of smul rather
  than an upper bound). `charge!` for reverse triangles as well.
* For example, bounds an array (`fun i => ...`) by recursing at one
  representative index; need `Fintype` and `Nonempty` (or `IsEmpty`).
  No quantifiers in hints: usually best to provide estimates on whole arrays.
  Smooth operations: if input `≲ 1` in norm then so is output (for
  proper input space, e.g. finite dimensional).
* As with `ugrow`, does **not** rewrite. Best results on clean inputs with
  ordinary syntax, consistent spelling and no metavariables; beta/zeta,
  tries defeq (instances transparency) for opaque real atoms. For instance,
  local definitions can hide operations and won't be zeta-delta reduced by
  the parser. Make sure expressions meant to be standard (constant in the
  ultrafilter index) look standard. Write reals `ℝ`.
* Common hypotheses for field calculations: canonical instances,
  real normed spaces in Type, static types and typeclasses, elementwise
  matrix norms (don't accidentally mix with other norms or instances!).
  As usual unsupported uses could result in kernel errors, timeouts etc.
  Use FastInstances scopes for performance. Keep problems small. Potentially
  expensive defeq / case splits / generating too many facts (we recurse on
  all terms, including in hints/constant terms). This is a heuristic and not
  aimed at completeness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Charge

set_option autoImplicit false

section

public section
open SmoothBranching.Ultra SmoothBranching.Ultra.Grow SmoothBranching.Ultra.Auction
variable (x y a b : Seq)

lemma cmpLe : Read.Rep Read.cR x a → Read.Rep Read.cR y b →
    (Ev (fun [i : UIdx] => x i ≤ y i)) → EL a b := by
  rintro rfl rfl; exact id

lemma cmpEq : Read.Rep Read.cR x a → Read.Rep Read.cR y b →
    (Ev (fun [i : UIdx] => x i = y i)) → EE a b := by
  rintro rfl rfl; exact id

end

meta section
open Lean Meta
open SmoothBranching.Ultra Parse
open SmoothBranching.Ultra.Auction (Problem Kind)

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Charge.charge

/-!
Use the price (`aprice`) engine. Low-level API (`Auction.Build`), doing our own
norm-positivity facts together with operation facts instead of running its hooks.
This is also to keep typeclass caching effective: we can work with the original
local instances when doing synthesis on terms inside the index binder (all spaces,
instances, operations are static). No price triggers.

The hook processes *all* opaque real atoms (`Auction.Token`). Even if atom
canonicalization identifies some expressions up to definitional equality, we try
for facts at each syntactically different one. For instance at an array expression,
even definitionally equal to some other token, we want to recurse into the body.

To re-feed those facts without looping, normalize types (beta reduction).
-/

/-- Normalize the syntax we'll feed to the engine. -/
def normForm (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun x =>
    match x with
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | .mdata _ b => return .done b
    | _ => return if x.isHeadBetaTarget then .visit x.headBeta else .done x)

def hy (i e : Expr) : Expr :=
  mkLambda `i .instImplicit (mkConst ``UIdx) (e.abstract #[i])

def liftEv (i t p : Expr) : Expr := ctor ``Ev.of_forall #[hy i t, hy i p]

def point (i p : Expr) : MetaM Expr := do
  return liftEv i (← instantiateMVars (← inferType p)) p

def pointEq (i x y : Expr) (pf? : Option Expr := none) : MetaM Expr := do
  let p ← if let some pf := pf? then pure pf else mkEqRefl x
  return liftEv i (mkApp3 (mkConst ``Eq [1]) (mkConst ``Real) x y) p

/-- At opaque `‖x‖`, if the type parameter of the norm differs from the inferred
type of x, send an equality to a corrected copy. Important when e.g. a product
is wrapped by a type alias. Canonical instances. -/
def alias? (i t : Expr) : MetaM (Option Expr) := do
  let orig := t.getArg! 0
  let x := t.appArg!
  let ty ← instantiateMVars (← inferType x)
  let ty ← if (← withReducible (whnf ty)).isConstOf ``Real then pure (mkConst ``Real)
    else liftM (normForm ty)
  if ty == orig then return none
  unless ty.isConstOf ``Real do
    if ← withImplicit (isDefEqGuarded ty orig) then return none
  let t' := mkApp3 t.getAppFn ty (t.getArg! 1) x
  return some (← pointEq i t t')

def empty? (i f : Expr) : MetaM (Array Expr) := do
  let some pf ← observing? (mkAppM ``empty #[f]) | return #[]
  return #[← point i pf]

def opFacts (i t x : Expr) (isNorm : Bool) (op : Op) : MetaM (Array Expr) := do
  match op with
  | .change y h? =>
    if !isNorm then return #[← pointEq i t y h?]
    let normFn := t.appFn!
    let pf? ← h?.mapM (mkCongrArg normFn)
    return #[← pointEq i t (mkApp normFn y) pf?]
  | .linear u a =>
    return #[ctor ``linear (u.args ++ #[u.f, u.h, hy i a])]
  | .joint u a b =>
    return #[ctor ``joint (u.args ++ #[u.f, u.h, hy i a, hy i b])]
  | .bilinear u a b =>
    return #[ctor ``bilinear (u.args ++ #[u.f, u.h, hy i a, hy i b])]
  | .smooth u a =>
    if !(a.containsFVar i.fvarId!) then return #[]
    let some hp ← observing? (do synthInstance (← mkAppOptM ``ProperSpace #[some u.src.ty, none]))
      | return #[]
    return #[ctor ``smooth (u.args ++ #[hp, u.f, u.h, hy i a])]
  | .pi .. =>
    let some pf ← observing? (mkAppM ``pi #[hy i x]) | empty? i x
    return #[pf]
  | .atom =>
    if x.isAppOfArity ``Matrix.vecEmpty 1 then empty? i x else return #[]

-- Use `vgrow` facts when possible (for instance, sharper on scalar multiplication),
-- except when a field rule is more likely to be useful.

def preferJet (x : Expr) : CoreM Bool := do
  if x.isAppOf ``Jet.run || x.isAppOf ``Jet.out then return true
  if x.isAppOf ``Prod.fst || x.isAppOf ``Prod.snd then
    if x.getAppNumArgs == 3 && x.appArg!.isAppOf ``Prod.mk then return true
  let .const n _ := x.getAppFn | return false
  return (unfoldExt.getState (← getEnv)).contains n

def tokenFacts (reverse : Bool) (i t : Expr) : MetaM (Array Expr) := do
  let isNorm := t.isAppOfArity ``Norm.norm 3
  if isNorm then
    if let some pf ← alias? i t then return #[pf]
  let x := if isNorm then t.appArg! else t
  let mut facts := #[]
  if isNorm then
    if let some pf ← observing? (mkAppM ``norm_nonneg #[x]) then
      facts := facts.push (← point i pf)
  let prefer ← preferJet x
  unless prefer do
    let ps ← Grow.vecHookWith reverse t
    if !ps.isEmpty then return facts ++ (← ps.mapM (point i))
  let op ← matchOp {} (· == i.fvarId!) x
  if prefer && (op matches .atom) then
    let ps ← Grow.vecHookWith reverse t
    if !ps.isEmpty then return facts ++ (← ps.mapM (point i))
  return facts ++ (← opFacts i t x isNorm op)

def facts (reverse : Bool) (body : Expr) : MetaM (Array Expr) := do
  let insts ← getLocalInstances
  withLocalDeclD `i (mkConst ``UIdx) fun i => do
    withLCtx (← getLCtx) insts do
      let t := body.instantiate1 i
      trace[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Charge.charge] "atom: {t}"
      let ps ← tokenFacts reverse i t
      let ps ← ps.mapM instantiateMVars
      for p in ps do
        if p.containsFVar i.fvarId! then
          throwError "charge: unexpected index dependence"
      return ps

open SmoothBranching.Ultra.Auction.Build (M input register)

/-- Frequent special cases: the hint is an (eventual) equality or weak inequality.
Same rule with a shorter proof. Writing the comparison lambda without an
`inferInstance` wrapper can avoid asking definitional equality to traverse e.g.
`‖f i‖` vs `‖f (inferInstance)‖`. -/
partial def pushEv (t p : Expr) : M Unit := withIncRecDepth do
  checkSystem "charge"
  match_expr (meta := false) t with
  | And x y =>
    let args := #[Auction.wrap x, Auction.wrap y, p]
    pushEv x (ctor ``Ev.left args)
    pushEv y (ctor ``Ev.right args)
  | LE.le α _ x y =>
    if α.isConstOf ``Real then cmp ``cmpLe x y else fallback
  | Eq α x y =>
    if α.isConstOf ``Real then cmp ``cmpEq x y else fallback
  | _ => fallback
where
  fallback := input (ctor ``Ev #[Auction.wrap t]) p false
  cmp (n : Name) (x y : Expr) : M Unit := do
    let a ← Auction.Build.parse .r x
    let b ← Auction.Build.parse .r y
    Auction.Build.rule n #[Auction.wrap x, Auction.wrap y, a.term, b.term, a.proof, b.proof, p] 0

def push (p : Expr) : M Unit := do
  let t ← instantiateMVars (← inferType p)
  unless ← isProp t do throwError "charge: expected proof"
  let t ← normForm t
  trace[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Charge.charge] "fact: {t}"
  if t.isAppOfArity ``Ev 1 then
    pushEv (mkApp t.appArg! (.bvar 0)).headBeta p
  else
    input t p false

def build (reverse : Bool) (target hn : Expr) (hs : Array Expr) : M Unit := do
  register (mkConst ``Grow.nil)
  register (mkConst ``Grow.one)
  input (← normForm target) hn true
  hs.forM push
  let mut i := 0
  let mut seen : _root_.Std.HashSet (Expr × Expr × Expr) := {}
  repeat
    let some token := (← getThe Problem).tokens[i]? | break
    i := i + 1
    if i > 512 then throwError "charge: too many atoms"
    if token.kind == .r then
      -- Same opaque atom (according to price) and same norm argument:
      -- avoid redundant hook work for different syntax for instances.
      if token.body.isAppOfArity ``Norm.norm 3 then
        let key := (token.atom, token.body.getArg! 0, token.body.appArg!)
        if seen.contains key then continue
        seen := seen.insert key
      checkSystem "charge facts"
      let ps ← facts reverse token.body
      ps.forM push

def core (reverse : Bool) (target : Expr) (hs : Array Expr) : MetaM Expr :=
  withLocalDeclD `hn (mkNot target) fun hn => do
    let settings := { abbreviations := false, triggers := false }
    let (_, problem) ← (build reverse target hn hs).run { settings }
    let proof ← problem.finish
    return ctor ``Classical.byContradiction #[target, ← mkLambdaFVars #[hn] proof]

/-- Entry point. Expects instantiated, well-typed target and proofs as for `charge`. -/
public def prove (target : Expr) (hs : Array Expr) (reverse : Bool := false) : MetaM Expr :=
  withNewMCtxDepth do
    unless ← isProp target do throwError "charge: expected proposition"
    let p ← instantiateMVars (← RelGrow.prove (core reverse) target hs)
    if ← hasAssignableMVar p then throwError "charge: unexpected metavariables"
    if (← getEnv).isExporting then check p
    return p

open Lean.Elab Tactic

def eval (reverse : Bool) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `charge fun target _ => do
    let hyps ← hs.mapM (elabTerm · none)
    prove (← instantiateMVars target) (← hyps.mapM instantiateMVars) reverse

/-- Norm growth tactic with field calculation rules. -/
scoped elab &"charge" "[" hs:term,* "]" : tactic => eval false hs.getElems

/-- `charge` with reverse triangles. -/
scoped elab &"charge!" "[" hs:term,* "]" : tactic => eval true hs.getElems

end
end

open SmoothBranching
open SmoothBranching.Ultra Jet
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

example (b : Bool) (x y : Hy (V 4)) (s : Hy ℝ) (L : V 4 →L[ℝ] ℝ)
    (hx : ‖x‖ ≲{b} s) (hy : ‖y‖ ≲{b} s) :
    ‖fun i => L x + y i‖ ≲{b} s := by charge [hx, hy]

example (z : Zone) (f : Jet z (V 4)) (p : ∀ [UIdx], z.Loc) (h : ‖f p‖ ≺ 1) :
    ‖(jet% x => ∑ i, f x i • f x).run p‖ ≺₀ ‖f p‖ := by charge [h]

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Charge
