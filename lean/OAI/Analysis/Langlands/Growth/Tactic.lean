module

public import OAI.Analysis.Langlands.Growth.Compile
public import OAI.Analysis.Langlands.Growth.Front
public import OAI.Analysis.Langlands.Growth.Search

/-!
# Growth comparison tactic

Heuristic tactic for the routine growth comparisons of these papers,
working with real or hyperreal scalars (also with embedded naturals, etc.).
For example, from `Huge x` for hyperreal x, one can deduce with a single
tactic that log x is subpower of x.
-/

meta section

namespace OAI.Analysis.Langlands.Growth

open Lean Meta

structure Config where
  zetaDelta := true
  delta := true
  instances := false
  matchLeaves := true
  spacing := true
  allPairs := false
  continuity := true
  dyadic := true
  extraK : Nat := 0
  dominance := true
  useSlopes := true
  report := false
  deriving Inhabited

/-! ### Failure diagnostics -/

open Simplex

/-- Compact display of a normalized atom. -/
def showAtom (ids : Std.HashMap Expr Nat) (e : Expr) (depth : Nat) : MessageData :=
  if e.isAppOf ``World.atom then m!"⟦{e.appArg!.appArg!}⟧"
  else if e.isAppOf ``World.zro then "0"
  else if e.isAppOf ``World.ln2 then "ln2"
  else if e.isAppOf ``World.one then "1"
  else if e.isAppOf ``World.nat then m!"{e.appArg!}"
  else if e.isAppOf ``World.sci then
    m!"(sci {e.appFn!.appFn!.appArg!} {e.appFn!.appArg!} {e.appArg!})"
  else match depth with
  | 0 =>
    if let some i := ids[e]? then m!"#{i}" else "…"
  | d+1 =>
    let n := e.getAppFn.constName!.getString!
    if e.getAppNumArgs == 2 then m!"({n} {showAtom ids e.appArg! d})"
    else m!"({n} {showAtom ids e.appFn!.appArg! d} {showAtom ids e.appArg! d})"

/-- Ordering of atoms that the tactic couldn't rule out. -/
def showStuck (p : Problem) (tab : Tab) : MessageData := Id.run do
  let atoms := p.atoms.push p.zero
  let val i := if i < p.atoms.size then tab.vars[i]!.val else .zero
  let order := (Array.range atoms.size).mergeSort (fun i j => !(val j).lt (val i))
  let mut ids := {}
  for i in [:atoms.size] do
    ids := Std.HashMap.insert ids atoms[i]! i
  let mut last := none
  let mut lines : Array MessageData := #[
    "Atom ordering not ruled out (NOT a counterexample).",
    "Differences: < infinitesimal, << appreciable, <<< huge."]
  for i in order do
    let v := val i
    let rel := match last with
      | none => "   "
      | some u => match (v.sub u).rank with
        | 4 => " < "
        | 5 => " <<"
        | 6 => "<<<"
        | _ => " = "
    last := some v
    lines := lines.push m!"{rel} #{i}: {showAtom ids atoms[i]! 3}"
  return MessageData.joinSep lines.toList "\n"

def refute (facts : Array Expr) (ds : Array Name) (cfg : Config) : MetaM Expr := do
  let t₀ ← IO.getNumHeartbeats
  let (input, asymptotic) ← Front.process facts { cfg with unfoldDefs := ds }
  let t₁ ← IO.getNumHeartbeats
  let p ← Compile.compile input { cfg with asymptotic }
  let t₂ ← IO.getNumHeartbeats
  let (result, nodes, stats, p) ← Search.search p
  let t₃ ← IO.getNumHeartbeats
  let report (t₄) : MessageData :=
    if cfg.report then
      m!"\ngrowth: {p.atoms.size} atoms, {p.forms.size} forms, {p.rules.size} rules, \
        {nodes.size} nodes; {repr stats}\n\
        hb front {(t₁-t₀)/1000}, compile {(t₂-t₁)/1000}, search {(t₃-t₂)/1000}, replay {(t₄-t₃)/1000}"
    else ""
  match result with
  | .ok conflict =>
    let pf ← Replay.replay p nodes conflict
    if cfg.report then logInfo (report (← IO.getNumHeartbeats))
    return pf
  | .error e =>
    let r := report t₃
    match e with
    | .size => throwError "growth: problem too large{r}"
    | .budget => throwError "growth: exhausted search budget{r}"
    | .depth => throwError "growth: too much branching{r}"
    | .stuck tab =>
      if cfg.report then throwError "growth: stuck{r}\n{showStuck p tab}"
      else throwError "growth: stuck (no contradiction found; +report for details)"

def ensureGround (e : Expr) : MetaM Expr := do
  let x ← instantiateMVars e
  if x.hasExprMVar then throwError "growth: unresolved metavariable"
  return x

def prove (goal : Expr) (args : Array Expr) (ds : Array Name) (cfg : Config) : MetaM Expr := do
  let goal ← ensureGround goal
  unless ← isProp goal do throwError "growth: expected a proposition"
  let args ← args.mapM ensureGround
  ensureGround (← go goal args)
where
  go (goal : Expr) (args : Array Expr) : MetaM Expr :=
    if goal.isFalse then refute args ds cfg
    else withLocalDeclD `h (mkNot goal) fun h => do
      let pf ← refute (args.push h) ds cfg
      return mkApp2 (mkConst ``Classical.byContradiction) goal (← mkLambdaFVars #[h] pf)

open Lean.Elab Tactic

private declare_config_elab elabGrowthConfig Config

public section

/--
`growth [h₁,...]` tries to prove a comparison via linear inequalities, growth
orders and log identities. Uses only **the given** facts (not all hypotheses).
In particular
use the canonical instances on ℕ ℤ ℚ ℝ and on the corresponding ultrapowers.
-/
syntax (name := tacticGrowth)
  &"growth" optConfig
  (colGt ppSpace "unfold " "[" ident,* "]")?
  (colGt ppSpace "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| growth $cfg:optConfig $[unfold [$names,*]]? $[[$hs,*]]?) =>
    withMainContext do
      let g ← getMainGoal
      let cfg ← elabGrowthConfig cfg
      let names := names.map (·.getElems) |>.getD #[]
      let ds ← names.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
      let hs := hs.map (·.getElems) |>.getD #[]
      let args ← hs.mapM fun h => elabTerm h none
      let pf ← prove (← g.getType) args ds cfg
      g.checkNotAssigned `growth
      unless (← getMainGoal) == g do throwError "growth: main goal changed"
      g.assign pf
      replaceMainGoal []

end
end OAI.Analysis.Langlands.Growth

end

/-! ## Convenience: reduce an eventual comparison to the ultrafilter setting. -/

public section

namespace OAI.Analysis.Langlands.Growth

open NumberTheory.Langlands

open Filter

lemma eventually {ι : Type*} {l : Filter ι} {p : ι → Prop}
    (h : ∀ U : UFrame ι, U.f ≤ l → ∀ᶠ i in U.f, p i) : ∀ᶠ i in l, p i :=
  mem_iff_ultrafilter.mpr fun v hv => h ⟨v⟩ hv

lemma atTopNat {p : ℕ → Prop}
    (h : ∀ U : UFrame ℕ, U.f ≤ atTop → Huge (U.cls fun n => (n : ℝ)) → ∀ᶠ n in U.f, p n) :
    ∀ᶠ n in atTop, p n := by
  refine eventually fun U hl => h U hl (huge_iff.mpr fun k => ?_)
  exact (U.cls_lt ..).mpr (hl ((eventually_gt_atTop k).mono fun _ e => Nat.cast_lt.mpr e))

lemma atTopReal {p : ℝ → Prop}
    (h : ∀ U : UFrame ℝ, U.f ≤ atTop → Huge (U.cls fun x => x) → ∀ᶠ x in U.f, p x) :
    ∀ᶠ x in atTop, p x := by
  refine eventually fun U hl => h U hl (huge_iff.mpr fun k => ?_)
  exact (U.cls_lt ..).mpr (hl (eventually_gt_atTop (k : ℝ)))

end OAI.Analysis.Langlands.Growth

