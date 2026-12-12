module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary
public meta import OAI.NumberTheory.EffectiveVojta.Extraction.ConstructorTree

/-!
# Constructing a dictionary of symbol labels

Given a goal `ManySortedModel.Traceable trail`, `agree_dict` collects labels
from `trail id`, builds the lookup function and proves agreement by
reflexivity. It visits shared subexpressions once.
-/

namespace OAI.NumberTheory.EffectiveVojta.Extraction

open ManySortedModel

universe u

variable {C : Type u}

/-! ## Helpers used in assembled terms -/

@[expose] public def noSlots : ℕ → Label C :=
  fun _ => .sort .prop

@[expose] public def slot (l : Label C) : ℕ → Label C :=
  fun _ => l

@[expose] public noncomputable def join (pivot : ℕ) (left right : ℕ → Label C) :
    ℕ → Label C :=
  fun n => Bool.rec (motive := fun _ => ℕ → Label C) right left (Nat.ble n pivot) n

public theorem useDictionary (trail : (Label C → Label C) → Trace C)
    (dict : ℕ → Label C) (h : trail (dict ∘ Label.key) = trail id) :
    Traceable trail :=
  ⟨dict, h⟩

/-! ## The tactic -/

public meta section

open Lean Meta Elab Tactic
open OAI.NumberTheory.EffectiveVojta.ManySortedModel (Trace Label Traceable)

private structure Instance where
  /-- Universe parameter `u`. -/
  u : Level
  /-- Context type. -/
  ctx : Expr

private def Instance.apply (s : Instance) (n : Name) : Expr :=
  mkApp (Lean.mkConst n [s.u]) s.ctx

private structure Scan where
  traces : Std.HashSet Expr := {}
  labels : Std.HashSet Expr := {}
  table : Std.HashMap Nat Expr := {}

private partial def asNat (e : Expr) : MetaM Nat := withIncRecDepth do
  let e := (← whnf e).consumeMData
  if let some n := e.rawNatLit? then return n
  if e.isConstOf ``Nat.zero then return 0
  if e.isAppOfArity ``Nat.succ 1 then return (← asNat e.appArg!).succ
  throwError "couldn't compute a key:{indentExpr e}"

private def registerLabel (s : Instance) (diagnose : Bool) (l : Expr) :
    StateRefT Scan MetaM Unit := do
  let l := (← whnf l).consumeMData
  if (← get).labels.contains l then return
  modify fun r => { r with labels := r.labels.insert l }
  let n ← asNat (mkApp (s.apply ``Label.key) l)
  match (← get).table[n]? with
  | some l' =>
    if diagnose then
      unless ← isDefEq l l' do
        throwError "dictionary collision (key {n}):{indentExpr l}\nvs{indentExpr l'}"
  | none =>
    modify fun r => { r with table := r.table.insert n l }

private partial def scan (s : Instance) (diagnose : Bool) (e : Expr) :
    StateRefT Scan MetaM Unit := withIncRecDepth do
  if (← get).traces.contains e then return
  modify fun r => { r with traces := r.traces.insert e }
  let e := (← whnf e).consumeMData
  match e.getAppFnArgs with
  | (``Trace.empty, #[_]) => pure ()
  | (``Trace.leaf, #[_, l]) => registerLabel s diagnose l
  | (``Trace.pair, #[_, t₁, t₂]) =>
    scan s diagnose t₁
    scan s diagnose t₂
  | _ => throwError "not a trace constructor:{indentExpr e}"

private partial def build (s : Instance) (xs : Array (Nat × Expr))
    (start stop : Nat) : Expr :=
  if stop ≤ start then s.apply ``noSlots
  else if stop == start + 1 then mkApp (s.apply ``slot) xs[start]!.2
  else
    let mid := (start + stop) / 2
    mkApp3 (s.apply ``join) (mkRawNatLit xs[mid - 1]!.1)
      (build s xs start mid) (build s xs mid stop)

/-- UniformSolver a closed goal `ManySortedModel.Traceable trail`. The trail with identity
must reduce to a trace, each label key must reduce to a numeral, labels
with same key must be definitionally equal, and the resulting dictionary
must satisfy agreement by reflexivity.

By default, try to give a useful error on collision (may be slower or give
false positives if elaborator `isDefEq` fails). `agree_dict only` leaves all
checks to final kernel comparison (errors may be huge). -/
elab "agree_dict" fast:(&" only")? : tactic =>
  closeMainGoalUsing `agree_dict fun goal _ => do
    let goal ← instantiateMVars goal
    requireClosed goal
    let (``Traceable, #[ctx, trail]) := goal.getAppFnArgs
      | throwError "expected Traceable goal"
    let s : Instance := ⟨goal.getAppFn.constLevels!.head!, ctx⟩
    let ident ← mkAppOptM ``id #[some (s.apply ``Label)]
    let tree := mkApp trail ident
    let diagnose := fast.isNone
    let (_, result) ← withTransparency .all <| (scan s diagnose tree).run {}
    let xs := result.table.toArray.qsort (fun a b => a.1 < b.1)
    let dict := build s xs 0 xs.size
    viaKernel goal (mkApp3 (s.apply ``useDictionary) trail dict (← mkEqRefl tree))

end

end OAI.NumberTheory.EffectiveVojta.Extraction
