module

public import OAI.Analysis.AsymptoticField.SequenceGrowth.TropicalComparison

/-!
# Auxiliary results for the growth tactic

* A loss cone for exact comparisons.
* Refinements of loss cones; transporting comparison facts in both directions.
* A few logical lemmas for constructing proof terms.
* Meta: normalization and rule-matching utilities.
-/

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace SequenceGrowth

namespace LossCone

-- Arguments in the same order as `val`.
theorem holds_nonneg (c : LossCone) [Scale] {E : ℕ → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] (x : ∀ i, E i) :
    Ev i, 0 ≤ c.val x i := holds_of_all (c.val_nonneg x)

variable {c d e : LossCone}

/-- Refinement of loss cones: every loss allowed by `c` is also allowed by `d`. -/
def Refines (c d : LossCone) : Prop := ∀ ⦃x⦄, c.ok x → d.ok x

theorem Refines.refl (c : LossCone) : c.Refines c := fun _ h => h

theorem Refines.trans (h : c.Refines d) (h' : d.Refines e) : c.Refines e :=
  fun _ hx => h' (h hx)

/-- No loss. -/
def sharp : LossCone where
  ok x := Ev i, x i ≤ 0
  zero := holds_of_all fun _ => le_rfl
  mono := by
    intro x y h h'
    internal i
    exact h.trans h'
  add := by
    intro x y h h'
    internal i
    exact add_nonpos h h'

theorem sharp_refines (c : LossCone) : sharp.Refines c := fun _ h => c.of_nonpos h

theorem sharp_one : ¬ sharp.ok 1 := fun h => fine_one (sharp_refines fine h)

theorem fine_refines_coarse : fine.Refines coarse := fun _ h => ⟨1, h 1 zero_lt_one⟩

variable [Scale]

theorem sharp_refines_arch : sharp.Refines arch := sharp_refines _

/-- If constants are absorbed, the archimedean comparison is a refinement. -/
theorem Absorbs.arch_refines (h : c.Absorbs) : arch.Refines c := by
  rintro x ⟨k, hk⟩
  obtain ⟨a, ha, hle⟩ := h _ (pow_pos zero_lt_two k)
  apply c.mono _ ha
  internal i
  exact le_of_not_gt fun hlt => (scalePower_lt hlt i).not_ge (hk.trans hle)

theorem arch_refines_fine : arch.Refines fine := fine_absorbs.arch_refines

variable {E F : ℕ → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, SeminormedAddCommGroup (F i)]

/-- Comparison under the loss convention `c`. -/
def Below (c : LossCone) (x : ∀ i, E i) (y : ∀ i, F i) : Prop :=
  Ev i, c.val x i ≤ c.val y i

variable {x : ∀ i, E i} {y : ∀ i, F i}

theorem not_below : ¬ c.Below x y ↔ Ev i, c.val y i < c.val x i := by
  simp only [Below, ← holds_not, not_le]

theorem Below.weaken (h : c.Refines d) (hxy : c.Below x y) : d.Below x y := by
  obtain ⟨a, ha, hle⟩ := c.val_le_iff.mp hxy
  exact d.val_le_iff.mpr ⟨a, h ha, hle⟩

theorem sharp_below : sharp.Below x y ↔ Ev i, ‖x i‖ ≤ ‖y i‖ := by
  constructor
  · intro h
    obtain ⟨a, ha, hle⟩ := sharp.val_le_iff.mp h
    change Ev i, a i ≤ 0 at ha
    internal i
    refine hle.trans ?_
    simpa using mul_le_mul_of_nonneg_right (scalePower_mono ha i) (norm_nonneg (y i))
  · exact sharp.val_mono

/-! These three lemmas transport a (positive or negative) comparison literal
to facts at the current LossCone. -/

theorem export_le (h : c.Refines d) (hxy : c.Below x y) :
    Ev i, d.val x i ≤ d.val y i :=
  hxy.weaken h

theorem export_lt (h : d.Refines c) (hxy : ¬ c.Below x y) :
    Ev i, d.val y i < d.val x i :=
  not_below.mp fun hle => hxy (hle.weaken h)

theorem export_lt_weak (h : c.Refines d) (hxy : ¬ c.Below x y) :
    Ev i, d.val y i ≤ d.val x i ∧ 0 < d.val x i := by
  have hlt := not_below.mp hxy
  have hle := export_le h (hlt.mono fun _ hi => hi.le)
  internal i
  exact ⟨hle, (d.val_pos ..).mpr ((c.val_pos ..).mp ((c.val_nonneg ..).trans_lt hlt))⟩

end LossCone

namespace GrowthTac

/-! ## Proof term combinators -/

theorem holds_map {p q : RepresentativeSequence Prop} (h : Holds p) (f : ∀ i, p i → q i) : Holds q :=
  h.mono f

theorem holds_neg {p : RepresentativeSequence Prop} : ¬Holds p → (Ev i, ¬p i) := holds_not.mpr

theorem negate_le (α : Type*) [LinearOrder α] (x y : α) : ¬ x ≤ y → y < x := not_le.mp

theorem negate_lt (α : Type*) [LinearOrder α] (x y : α) : ¬ x < y → y ≤ x := not_lt.mp

theorem bridge_not {p q : Prop} (h : p ↔ q) : ¬p → ¬q := mt h.mpr

theorem holds_pair {p q : RepresentativeSequence Prop}
    (hp : Holds p) (hq : Holds q) : Ev i, p i ∧ q i :=
  hp.and hq

theorem finish {p : RepresentativeSequence Prop}
    (hp : Holds p) (contra : ∀ i, p i → False) : False := by
  obtain ⟨i, h⟩ := hp.exists
  exact contra i h

end GrowthTac

end SequenceGrowth

end

public meta section

namespace SequenceGrowth.GrowthTac

open Lean Meta

initialize registerTraceClass `OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search
initialize registerTraceClass `OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search.rules

/-- Syntactic head symbol (or a default key). -/
def head (e : Expr) : Name := e.getAppFn.constName?.getD .anonymous

def holds (p : Expr) : Expr := mkApp (mkConst ``Holds) p

def withIndex {α} (k : Expr → MetaM α) : MetaM α :=
  withLocalDeclD `i (mkConst ``Nat) k

/-! ## Recognizing relation symbols and operations -/

/-- We run with `.reducible` transparency. In particular, `≥` and `>` reduce
to `≤` and `<`; `≠` reduces to a negation. -/
def exposeProp (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if head e == ``Holds then return e
  let e ← whnf e
  if head e == ``Filter.Eventually then
    -- Possibly an unfolded `Holds`.
    if ← isDefEq (e.getArg! 0) (mkConst ``Nat) then
      let h := holds e.appFn!.appArg!
      if ← isDefEq e h then return h
  return e

/-- Arity of standard operations with Pi instances. -/
private def piArity? : Name → Option Nat
  | ``HAdd.hAdd | ``HSub.hSub | ``HMul.hMul | ``HDiv.hDiv
    | ``HPow.hPow | ``HSMul.hSMul => some 6
  | ``Neg.neg | ``Inv.inv | ``OfNat.ofNat | ``NatCast.natCast => some 3
  | ``Max.max | ``Min.min => some 4
  | _ => none

/-- Clean up immediate arguments after unfolding class projections.
In particular, this helps detect syntactically constant sequences after
exposing Pi operations (including numerals). -/
private def cleanArgs (e : Expr) : Expr :=
  e.withApp fun f args =>
    mkAppN f <| args.map fun a =>
      a.headBeta.withApp fun g bs => mkAppN g (bs.map (·.headBeta))

/-- Try to push an application through pointwise Pi operations. -/
private def pushPi (e : Expr) : MetaM Expr := do
  if let some arity := piArity? (head e) then
    if arity < e.getAppNumArgs then
      let mut cur := e
      for _ in [:16] do
        let some next ← withReducibleAndInstances <| unfoldDefinition? cur | break
        cur ← whnf next
        if piArity? (head cur) == some cur.getAppNumArgs then return cleanArgs cur
  return e

/-- Head normalization to expose supported operations on terms.
Partial by design (all transformations are definitional). -/
def exposeOp (e : Expr) : MetaM Expr := do
  let e ← pushPi (← whnf e)
  -- Restore two reducible definitions to the form used in rules.
  if head e == ``NatCast.natCast then
    return mkAppN (mkConst ``Nat.cast e.getAppFn.constLevels!) e.getAppArgs
  if let .proj ``Prod i p := e then
    let type ← whnf (← inferType p)
    if type.isAppOfArity ``Prod 2 then
      let proj := if i == 0 then ``Prod.fst else ``Prod.snd
      return mkAppN (mkConst proj type.getAppFn.constLevels!) (type.getAppArgs.push p)
  return e

/-- Normalize the two operands of a comparison proposition. -/
def exposeArgs (e : Expr) : MetaM Expr := do
  unless [``Eq, ``LE.le, ``LT.lt].contains (head e) do return e
  return mkApp2 e.appFn!.appFn! (← exposeOp e.appFn!.appArg!) (← exposeOp e.appArg!)

/-! ## Preprocessing facts -/

structure Fact where
  type : Expr
  proof : Expr
  deriving Inhabited

def inferFact (proof : Expr) : MetaM Fact :=
  return ⟨← instantiateMVars (← inferType proof), proof⟩

private def mapUnderHolds (p : Expr) (h : Expr) (normalize : Fact → MetaM (Array Fact)) :
    MetaM (Array Fact) :=
  withIndex fun i => do
    let type := p.beta #[i]
    withLocalDeclD `h type fun hp => do
      (← normalize ⟨type, hp⟩).mapM fun ⟨q, hq⟩ => do
        if q.containsFVar hp.fvarId! then
          throwError "unexpected dependency normalizing a fact"
        let q ← mkLambdaFVars #[i] q
        let proof ← if hq == hp then
            pure h
          else
            pure <| mkApp4 (mkConst ``holds_map) p q h (← mkLambdaFVars #[i, hp] hq)
        return ⟨holds q, proof⟩

/-- Split conjunctions; reduce double negation; push negation through `Ev`
and inequalities (expecting linear orders); normalize heads of predicates
and operands of comparisons. -/
partial def normalize (f : Fact) : MetaM (Array Fact) := withIncRecDepth do
  Core.checkSystem "growth"
  let p ← exposeProp f.type
  let h := f.proof
  match head p with
  | ``And =>
    return (← normalize ⟨p.appFn!.appArg!, .proj ``And 0 h⟩) ++
      (← normalize ⟨p.appArg!, .proj ``And 1 h⟩)
  | ``Holds => mapUnderHolds p.appArg! h normalize
  | ``Not =>
    let q ← exposeProp p.appArg!
    match head q with
    | ``Not =>
      normalize ⟨q.appArg!, mkApp2 (mkConst ``of_not_not) q.appArg! h⟩
    | ``Holds =>
      let r := q.appArg!
      let nr ← withIndex fun i => mkLambdaFVars #[i] (mkNot (mkApp r i))
      mapUnderHolds nr (mkApp2 (mkConst ``holds_neg) r h) normalize
    | ``LE.le | ``LT.lt =>
      let lemmaName := if head q == ``LE.le then ``negate_le else ``negate_lt
      let f ← mkAppM lemmaName #[q.getArg! 0, q.appFn!.appArg!, q.appArg!]
      let premise := (← inferType f).bindingDomain!
      unless ← withReducibleAndInstances (isDefEq premise p) do
        throwError "cannot negate inequality {p}"
      normalize (← inferFact (mkApp f h))
    | _ => return #[⟨mkNot (← exposeArgs q), h⟩]
  | _ => return #[⟨← exposeArgs p, h⟩]

/-! ## Rule matching -/

inductive RuleKind
  /-- Conclusion `P ↔ ...`: `P` is the pattern. -/
  | bridge
  /-- Conclusion `P → ...` (last binder): `P` is the pattern. -/
  | forward
  /-- The conclusion itself is the pattern. -/
  | backward
  /-- Conclusion `Ev i, c.val x i ≤ ...` (or `=`, etc., or a
  conjunction with such a left conjunct). Pattern `c.val x`. -/
  | node

/-- Shape-directed attempt to instantiate pattern variables, to be followed
by instance synthesis and verification of the match (`isDefEq`).
Recurse through lambdas and applications of constants; skip derived instance
arguments, since unifying them may only become possible after the synthesis step.
-/
private partial def matching (p t : Expr) : MetaM Bool := withIncRecDepth do
  Core.checkSystem "growth"
  let p := p.consumeMData.headBeta
  let t := t.consumeMData.headBeta
  unless p.hasExprMVar do return ← isDefEq p t
  if p.isLambda && t.isLambda then
    unless ← isDefEq p.bindingDomain! t.bindingDomain! do return false
    return ← withLocalDeclD t.bindingName! t.bindingDomain! fun x =>
      matching (p.bindingBody!.instantiate1 x) (t.bindingBody!.instantiate1 x)
  if let .const n _ := p.getAppFn then
    if t.isAppOfArity n p.getAppNumArgs then
      let mut type := (← getConstInfo n).type
      for a in p.getAppArgs, b in t.getAppArgs do
        if type.isForall && type.binderInfo == .instImplicit then
          -- Direct extraction is useful, in particular for the
          -- seminormed group structure argument of `val`.
          if a.isMVar then
            discard <| isDefEq a b
        else
          unless ← matching a b do return false
        if type.isForall then type := type.bindingBody!
      return true
  isDefEq p t

inductive Slot
  | known (arg : Expr)
  | need (type : Expr)

/-- An instance of a rule, possibly depending on side conditions represented by
independent holes in the argument list. -/
structure Step where
  fn : Expr
  args : Array Slot
  conclusion : Expr

/-- Solve the side conditions. In a forward step the very last binder is
the input fact (give its proof as `last?`). -/
def Step.apply? {m} [Monad m] (step : Step) (side? : Expr → m (Option Expr))
    (last? : Option Expr := none) : m (Option Fact) := do
  let mut proof := step.fn
  for arg in step.args, i in [:step.args.size] do
    match arg with
    | .known value =>
      proof := mkApp proof value
    | .need type =>
      let value ← if i + 1 == step.args.size && last?.isSome then pure last? else side? type
      let some value := value | return none
      proof := mkApp proof value
  return some ⟨step.conclusion, proof⟩

private def RuleKind.pattern (kind : RuleKind) (ms : Array Expr) (type : Expr) : MetaM Expr := do
  let error := throwError "invalid growth rule ending in {type}"
  let type := type.consumeMData
  match kind with
  | .bridge =>
    unless type.isAppOfArity ``Iff 2 do error
    return type.appFn!.appArg!
  | .forward =>
    let some m := ms.back? | throwError "expected at least one binder"
    m.mvarId!.getType
  | .backward => return type
  | .node =>
    unless type.isAppOfArity ``Holds 1 && type.appArg!.isLambda do error
    let mut b := type.appArg!.bindingBody!.consumeMData
    if head b == ``And then b := b.appFn!.appArg!.consumeMData
    unless b.getAppNumArgs ≥ 2 do error
    let lhs := b.appFn!.appArg!.consumeMData
    unless lhs.isAppOfArity ``LossCone.val 6 do error
    let pattern := lhs.appFn!
    if pattern.hasLooseBVars then error
    return pattern

private def fill (ms : Array Expr) (bis : Array BinderInfo) (cone : Expr) : MetaM Bool := do
  for m in ms, bi in bis do
    let id := m.mvarId!
    unless ← id.isAssignedOrDelayedAssigned do
      let type ← instantiateMVars (← id.getType)
      if bi == .instImplicit then
        let .some instanceValue ← trySynthInstance type | return false
        unless ← isDefEq m instanceValue do return false
      else if type.isConstOf ``LossCone then
        -- An additional loss cone argument not inferred by matching
        -- refers to the current loss cone.
        unless ← isDefEq m cone do return false
  return true

/-- Instantiate a rule on a target expression. Best-effort matching; fails
if unresolved variables aren't independent arguments. -/
def step? (lemmaName : Name) (kind : RuleKind) (cone target : Expr) :
    MetaM (Option Step) := do
  let f ← mkConstWithFreshMVarLevels lemmaName
  let (ms, bis, conclusion) ← forallMetaTelescope (← inferType f)
  let pattern ← kind.pattern ms conclusion
  let ok ← checkpointDefEq (mayPostpone := false) do
    unless ← matching pattern target do return false
    unless ← fill ms bis cone do return false
    let pattern ← instantiateMVars pattern
    if pattern.hasExprMVar then return false
    isDefEq pattern target
  unless ok do
    trace[OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search.rules]
      "{lemmaName} didn't match {target}"
    return none
  let conclusion ← instantiateMVars conclusion
  let f ← instantiateMVars f
  if f.hasMVar || conclusion.hasMVar then return none
  let mut args := #[]
  for m in ms do
    let type ← instantiateMVars (← m.mvarId!.getType)
    if type.hasMVar then return none
    let id := m.mvarId!
    if ← id.isAssignedOrDelayedAssigned then
      let value ← instantiateMVars m
      if value.hasMVar then return none
      args := args.push (.known value)
    else
      args := args.push (.need type)
  trace[OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.search.rules]
    "{lemmaName} matched {target}"
  return some ⟨f, args, conclusion⟩

end SequenceGrowth.GrowthTac

end

end OAI.Analysis.AsymptoticField
