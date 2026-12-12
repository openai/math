module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TheoryExtension
public meta import Lean.Elab.App
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Constructing a finite event by specialization

`at_generic M => ...` builds an event. Inside the block, `here% h` specializes
an event `h : Event P` to a proof of `P M`.

The elaborator collects the individual events used by the block and intersects
them. Every specialization must refer to an event available before introducing
`M`. The kernel checks the resulting proof over this finite intersection.
-/

namespace OAI.NumberTheory.EffectiveVojta.Generic
open ManySortedModel

universe u
variable {C : Type u}

@[expose] public def cons (p q : ManySortedModel C → Prop) (x : ManySortedModel C) : Prop :=
  p x → q x

@[expose] public def Grant (x : ManySortedModel C) : Prop :=
  ∀ p, Event p → p x

open Lean Meta Elab Tactic

public meta section

/-- `C : Type u` -/
structure Ground where
  u : Level
  C : Expr
deriving Inhabited

/-- Recognize (syntactically, modulo head beta and metadata) an `Event` type. -/
def Ground.match? (ty : Expr) : Option (Ground × Expr) :=
  match (ty.headBeta.consumeMData).getAppFnArgs with
  | (``Event, #[ctx, p]) =>
      let u := ty.headBeta.consumeMData.getAppFn.constLevels!.head!
      some (⟨u, ctx⟩, p)
  | _ => none

def Ground.const (g : Ground) (n : Name) : Expr :=
  mkApp (mkConst n [g.u]) g.C

def Ground.models (g : Ground) : Expr := g.const ``ManySortedModel

def Ground.predType (g : Ground) : Expr :=
  .forallE .anonymous g.models (.sort .zero) .default

/-- The generic tactic context. `hyp : Grant x`. -/
structure Point extends Ground where
  x : Expr
  hyp : Expr

/-- Find the generic point in the tactic context. -/
def Point.find : MetaM Point := do
  for id in (← getLCtx).getFVarIds.reverse do
    let ty ← instantiateMVars (← id.getType)
    let (``Grant, #[ctx, x]) := ty.getAppFnArgs | continue
    unless x.isFVar do
      throwError "generic point is not a free variable"
    return ⟨⟨ty.getAppFn.constLevels!.head!, ctx⟩, x, .fvar id⟩
  throwError "expected at_generic context"

/-- Try making `e` depend only on variables with index less than `cut`. -/
def trim? (cut : Nat) (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  let lctx ← getLCtx
  let ok e := !(Expr.hasAnyFVar e fun i => cut ≤ (lctx.get! i).index) &&
    !e.hasExprMVar
  if ok e then return some e
  if e.hasExprMVar then return none
  let e' ← zetaReduce e
  return if ok e' then some e' else none

def Point.claim (s : Point) (p e : Expr) : Expr := mkApp2 s.hyp p e

private structure Slot where
  p : Expr
  e : Expr

private def Ground.elab (g : Ground) (stx : Syntax) : TermElabM Slot := do
  let p ← mkFreshExprMVar g.predType
  let e ← Term.elabTermEnsuringType stx (mkApp (g.const ``Event) p)
  return ⟨p, e⟩

private def runHere (stx : Syntax) : TermElabM Expr := do
  let s ← Point.find
  let slot ← Term.withSynthesize <| s.toGround.elab stx
  let cut := (← s.x.fvarId!.getDecl).index
  let trim (t : Expr) : MetaM Expr := do
    let some t ← trim? cut t
      | throwError "event depends on late parameters or has metavariables:{indentExpr t}\n\
          The event must be fixed before at_generic. Provide event parameters \
          explicitly (or inferable from context type C)."
    return t
  return s.claim (← trim slot.p) (← trim slot.e)

/-- Specialize `lemma : Event P` to the generic `M` and insert
implicit arguments. Parser: `(here% lemma) args...`. See `at_generic`. -/
syntax:max (name := hereTerm) "here% " term:max : term

@[term_elab hereTerm] def elabHere : Term.TermElab := fun stx expected =>
  withRef stx do Term.elabAppArgs (← runHere stx[1]) #[] #[] expected false false

/-- Variant of `here%` not inserting implicits by itself. -/
elab:max "here_raw% " h:term:max : term => runHere h

-- Make Event q via Event.mp repeated, from ∀ M, p₁ M → ... → q M.
private def Ground.combine (g : Ground) (goal : Expr) (slots : Array Slot)
    (proof : Expr) : Expr := Id.run do
  let mut suffix := goal
  let mut frames := []
  for slot in slots.reverse do
    frames := mkApp3 (g.const ``Event.mp) slot.p suffix slot.e :: frames
    suffix := mkApp2 (g.const ``cons) slot.p suffix
  let base := mkApp2 (g.const ``Event.of_forall) suffix proof
  return frames.foldl (init := base) fun e f => mkApp f e

-- Find uses of the grant; require saturated uses only, at events known before M.
private def collect (x grant proof : Expr) : MetaM (Array Slot) := do
  let late (e : Expr) :=
    e.hasLooseBVars || e.containsFVar x.fvarId! || e.containsFVar grant.fvarId!
  let (_, ps) ← StateT.run (s := #[]) <| proof.forEach' (m := StateT (Array Slot) MetaM) fun e => do
    if !e.hasFVar then return false
    if let .app (.app f p) u := e then
      if f == grant then
        if late p || late u then
          throwError "at_generic: late dependency in proof"
        modify (·.push ⟨p, u⟩)
        return false
    if e == grant then
      throwError "at_generic: hidden hypothesis used partially in proof.\n\
        Try binding here% facts with 'have' before using other tactics. \
        Avoid reverting generic point or earlier declarations."
    return true
  return ps

private def runGeneric (g : Ground) (goal : Expr) (tag : Name) (xStx tac : Syntax) :
    TacticM Expr := withLocalDeclD xStx.getId g.models fun x => do
  Term.addLocalVarInfo xStx x
  withLocalDecl (kind := .implDetail) (← mkFreshUserName `grant) .default
      (mkApp (g.const ``Grant) x) fun grant => do
    let proof ← mkFreshExprSyntheticOpaqueMVar (goal.beta #[x]) tag
    let gs ← evalTacticAt tac proof.mvarId!
    if !gs.isEmpty then
      throwError "unsolved goals\n{goalsToMessageData gs}"
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then
      throwError "proof contains metavariables"
    let slots ← collect x grant proof
    let tx ← slots.mapM fun s => do
      return (← mkFreshUserName `ticket, mkApp s.p x)
    withLocalDeclsDND tx fun tickets => do
      -- Replace each use with the corresponding hypothesis. This replacement
      -- doesn't change the term up to definitional equality, by proof
      -- irrelevance. The grant hypothesis is now no longer used.
      let repl := Std.HashMap.ofList
        (((slots.map fun s => mkApp2 grant s.p s.e).zip tickets).toList)
      let proof := proof.replace fun e =>
        if e.hasFVar then repl[e]? else some e
      if proof.containsFVar grant.fvarId! then
        throwError "at_generic: failed to replace some uses"
      return g.combine goal slots (← mkLambdaFVars (#[x] ++ tickets) proof)

/-- `at_generic M => tacs` builds an `Event Q`. Within `tacs` (proving `Q M`),
`here% lemma` specializes `lemma : Event P` to `M`.

Caveats:

* Event must only depend on things declared **before** `at_generic`.
  Provide event parameters explicitly (or inferable from context type `C`).
* Use for complete proofs (no unresolved metavariables).
* Uses a hidden temporary hypothesis, whose uses in the proof term
  must pass a final syntactic check. Use `have h := here% ...` in case
  of problems. Avoid reverting things from before `at_generic`.
-/
elab "at_generic " x:ident " => " tac:tacticSeq : tactic =>
  closeMainGoalUsing `at_generic fun type tag => do
    let type ← instantiateMVars type
    if type.hasExprMVar then throwError "at_generic: goal contains metavariables"
    let some (g, goal) := Ground.match? type
      | throwError "expected Event goal"
    runGeneric g goal tag x tac

/-- Like `filter_upwards` for `Event`; `event_upwards [u, v] with M h₁ h₂`.
Uses only `Event.mp`, `Event.of_forall`.
-/
syntax "event_upwards" " [" term,* "]" (" with" (ppSpace colGt term:max)+)? : tactic

macro_rules
| `(tactic| event_upwards [$evs,*] $[with $ns*]?) => do
  let mut pf ← `(Event.of_forall ?_)
  for ev in evs.getElems do
    pf ← `(Event.mp $ev $pf)
  match ns with
  | none => `(tactic| refine $pf)
  | some ids => `(tactic| (refine $pf; intro $ids*))

end
end OAI.NumberTheory.EffectiveVojta.Generic
