module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Abig.Abig

/-!
The `kraces` tactic and management of largeness requests for `races`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Races

public section
namespace P

open Filter

lemma enough (x : ℝ) : ∀ᶠ k in huge, AtLeast k x :=
  Knob.tendsto_cast_u.eventually (eventually_ge_atTop x)

lemma takeL (k : Knob) (x y : ℝ) (h : AtLeast k (max x y)) : AtLeast k x :=
  (le_max_left ..).trans h

lemma takeR (k : Knob) (x y : ℝ) (h : AtLeast k (max x y)) : AtLeast k y :=
  (le_max_right ..).trans h

lemma constant (α : Type*) (l : Filter α) (p : Prop) (h : p) :
    ∀ᶠ _ in l, p := .of_forall fun _ => h

end P
end

open Lean Meta Elab Tactic
open BSD.Flat.Dim

public meta section


/-- Snapshot of an enclosing `abegin`, assuming stable context as in `abig`. -/
structure Frame where
  x : FVarId
  cutoff : Nat -- start index (the hidden book)

/-- Find most recent frame matching domain, filter, point. -/
def findFrame? (ok : Expr → Expr → Expr → Bool) : MetaM (Option Frame) := do
  let lctx ← getLCtx
  lctx.findDeclRevM? fun d => do
    if !d.type.isAppOfArity ``Abig.Valid 4 then return none
    let #[α,l,.fvar b,.fvar x] := (← instantiateMVars d.type).getAppArgs
      | return none
    if !ok α l (mkFVar x) then return none
    let cutoff := (← b.getDecl).index
    return some ⟨x,cutoff⟩

def knobFrame? (k : Expr) : MetaM (Option Frame) :=
  findFrame? fun α l x => x == k && α.isConstOf ``Knob && l.isConstOf ``huge

/-- If needed, zeta (without beta) to bring an expression to before
the frame. Conservative: does not expand the hidden book or `have` vars. -/
partial def Frame.before? (f : Frame) (e : Expr) : MetaM (Option Expr) :=
  (go e).run' ∅
where
  go (e : Expr) : StateRefT (Std.HashMap FVarId Expr) MetaM (Option Expr) :=
    Core.withIncRecDepth do
    if e.hasExprMVar then return none
    let mut changed := false
    for y in (Lean.collectFVars {} e).fvarIds do
      let i := (← y.getDecl).index
      if i < f.cutoff then continue
      if i == f.cutoff then return none
      changed := true
      if !(← get).contains y then
        let some v ← y.getValue? | return none
        let some w ← go (← instantiateMVars v) | return none
        modify fun s => s.insert y w
    if !changed then return some e
    let s ← get
    return some (e.replace fun x => x.fvarId?.bind (s[·]?))


def scalarState (k : Expr) : MetaM ScalarState := do
  let frame ← knobFrame? k
  let db ← PosDB.collect
  return {
    k, db
    eligible := fun c => do
      let some f := frame | return false
      return (← f.before? c).isSome
  }

/-- Assign a generated proof to a goal in its original context.
The proof is expected to be complete and of the right type by construction;
(as usual for raw Expr tactics) we rely on kernel checks of final declarations. -/
def assignProof (g : MVarId) (pf : Expr) : MetaM Unit := do
  let pf ← instantiateMVars pf
  if pf.hasExprMVar then throwError "unexpected metavariable in races proof"
  unless (← g.isAssignable) && !(← g.isAssignedOrDelayedAssigned) do
    throwError "can't assign races goal"
  unless ← g.checkedAssign pf do throwError "failed races assignment"

private def scalarScope (e : Expr) : MetaM Unit := do
  if e.hasExprMVar then throwError "unexpected metavariable in largeness claim"
  for x in (Lean.collectFVars {} e).fvarIds do
    if !(← getLCtx).contains x then
      throwError "variable out of scope in largeness claim"


/-- Obtain a pointwise fact from its eventual version, using one ordinary
`abig` at each frame from here back to x. Both inputs have already been
brought back to the right scope. -/
partial def request (x : FVarId) (prop eventPf : Expr) : TacticM Expr :=
  Core.withIncRecDepth do
    scalarScope prop
    unless (← getLCtx).contains x do throwError "lost abegin binder"
    let pf ← mkFreshExprMVar (some prop) .syntheticOpaque
    let goals ← getGoals
    let g ← try
      setGoals [pf.mvarId!]
      Abig.elabABig (← `(tactic| abig))
      let [g] ← getGoals | throwError "expected one goal from abig"
      pure g
    finally
      setGoals goals
    g.withContext do
      if !(← getLCtx).contains x then
        scalarScope eventPf
        assignProof g eventPf
      else
        -- Another frame to cross: request same claim, constant here.
        let t ← instantiateMVars (← g.getType)
        unless t.isAppOfArity ``Filter.Eventually 3 do
          throwError "expected eventuality after abig"
        let h ← request x prop eventPf
        let c := mkConst ``P.constant t.getAppFn.constLevels!
        assignProof g (mkApp4 c (t.getArg! 0) (t.getArg! 2) prop h)
    instantiateMVars pf

/-- Maximum of all largeness requests actually used, with handler
filling in all proofs once we know the maximum handled. -/
private partial def combine (k : Expr) (a : Array (Expr × MVarId)) (i n : Nat) :
    Expr × (Expr → MetaM Unit) :=
  if n ≤ 1 then
    let (c,g) := a[i]!
    (c, assignProof g)
  else
    let m := n/2
    let (x,f) := combine k a i m
    let (y,g) := combine k a (i+m) (n-m)
    (maxR x y, fun h => do
      f (call ``P.takeL #[k,x,y,h])
      g (call ``P.takeR #[k,x,y,h]))

/-- Finish a proof, issuing any largeness requests as a single batch. -/
def finish (pf : Expr) (s : ScalarState) : TacticM Unit := do
  let pf ← instantiateMVars pf
  let used := (pf.collectMVars {}).result
  unless used.isEmpty do
    let k := s.k
    let some f ← knobFrame? k | throwError "unresolved metavariable in races proof"
    let requests : Std.HashMap MVarId Expr :=
      s.requests.fold (init := ∅) fun m c g =>
        if let some id := g then m.insert id c else m
    let a ← used.mapM fun g => do
      let some c := requests[g]? | throwError "unresolved metavariable in races proof"
      return (c,g)
    let (c,fill) := combine k a 0 a.size
    let some c' ← f.before? c | throwError "failed to back up knob claim"
    let h ← request f.x (call ``P.AtLeast #[k,c']) (call ``P.enough #[c'])
    fill h
  assignProof (← getMainGoal) pf
  replaceMainGoal []


def claimOf (p : Expr) : MetaM Claim := do
  let p ← instantiateMVars p
  if p.hasExprMVar then throwError "expected no metavariables"
  let some c := claim? p | throwError "expected comparison of naturals, integers or reals"
  return c

def recentKnob : MetaM Expr := do
  let k? ← (← getLCtx).findDeclRevM? fun d => do
    return if (← instantiateMVars d.type).isConstOf ``Knob then some d.toExpr else none
  let some k := k? | throwError "no Knob variable found"
  return k

/--
`kraces` solves arithmetic comparisons involving `k.u` and other constants.
If necessary (and inside `abegin k`), requests that `k.u` be sufficiently
large. Uses most recent Knob variable; override by `kraces (k := ...)`.

The tactic handles rational functions of `k.u`, with `k.a = 1/k.u`.
For a symbolic coefficient or denominator, give any needed sign
hypothesis explicitly. Unrecognized expressions are treated as atoms,
and local definitions are left folded. There are no rules for division
in `ℕ` or `ℤ`. To inspect a failed comparison, use
`set_option trace.OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.races true`.
-/
syntax (name := kracesTac) &"kraces" (" (" &"k" " := " term ")")? : tactic

@[tactic kracesTac] def elabKRaces : Tactic := fun stx =>
  withMainContext do
    let `(tactic| kraces $[(k := $t)]?) := stx | throwUnsupportedSyntax
    let k ← match t with
      | none => recentKnob
      | some t => elabTermEnsuringType t (some (mkConst ``Knob))
    let k ← instantiateMVars k
    if k.hasExprMVar then throwError "expected Knob without metavariables"
    let c ← claimOf (← getMainTarget)
    let (pf,s) ← (Scalar.solve c).run (← scalarState k)
    finish pf s

end
end BSD.FullSha.Races

/-! Examples. -/

open BSD.FullSha Filter

example (k : Knob) :
    3*k.a + 1 / (k.u:ℝ)^3 < 0.1 := by kraces

example (k : Knob) (x : ℝ) :
    ((k.u:ℝ)+x)^2 - 2*(x*k.u) ≥ x^2 := by kraces

example (k : Knob) :
    k.u^3 > min k.u (k.u - 1) := by kraces

example (g : ℕ) (hg : 0 < g) :
    ∀ᶠ k in huge, ∀ᶠ _s in k.life, 2*k.a < 1/(g:ℝ) := by
  abegin k =>
    abegin s =>
      kraces

end OAI.NumberTheory.BirchSwinnertonDyer
