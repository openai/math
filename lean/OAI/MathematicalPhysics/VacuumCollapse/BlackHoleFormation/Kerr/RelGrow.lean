module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# `relgrow`

Like `ugrow`, also understanding `x ≲{b} y` as top-level hint or goal.
Internally preprocessed as `x ≲ y ∧ s(b) * x ≺₀ y` with a flag
`s : Bool → ℝ`; or simply `x ≲ y` / `x ≺₀ y` for literals false/true.
Treats nonliteral Booleans as independent atoms (e.g., no simplification of
`b && c`; if mixing literals and defeq nonliterals normalize inputs first).

`relvgrow` and `relvgrow!` similarly extend `vgrow` and `vgrow!`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.RelGrow

set_option autoImplicit false

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching.Ultra

@[expose] public def bit : Bool → ℝ
  | true => 1
  | false => 0

public theorem split (b : Bool) (x y : Hy ℝ) :
    (x ≲{b} y) ↔ (x ≲ y) ∧ (bit b * x ≺₀ y) := by
  cases b
  · exact ⟨fun h => ⟨h, by simp only [bit]; ugrow []⟩, fun h => h.1⟩
  · simp only [bit, one_mul]
    exact ⟨fun h => ⟨h.bound, h⟩, fun h => h.2⟩

public theorem asBound (x y : Hy ℝ) : (x ≲{false} y) ↔ (x ≲ y) := Iff.rfl

public theorem asLittle (x y : Hy ℝ) : (x ≲{true} y) ↔ (x ≺₀ y) := Iff.rfl

meta section
open Lean Meta Elab Tactic

def unfold? (p : Expr) : Option Expr :=
  match_expr p.consumeMData.headBeta with
  | Rel b x y =>
    let b := b.consumeMData.headBeta
    if b.isConstOf ``Bool.true then some (mkApp2 (mkConst ``asLittle) x y)
    else if b.isConstOf ``Bool.false then some (mkApp2 (mkConst ``asBound) x y)
    else some (mkApp3 (mkConst ``split) b x y)
  | _ => none

/-- Preprocess top-level `≲{b}` to ordinary ugrow constraints, then call `core`.
Expects metavariables instantiated in target and hints. -/
public def prove (core : Expr → Array Expr → MetaM Expr) (target : Expr) (hs : Array Expr) :
    MetaM Expr := do
  let hs ← hs.mapM fun h => do
    let some e := unfold? (← instantiateMVars (← inferType h)) | return h
    return mkApp (.proj ``Iff 0 e) h
  let some e := unfold? target | core target hs
  return mkApp (.proj ``Iff 1 e) (← core (← inferType e).appArg! hs)

def tactic (core : Expr → Array Expr → MetaM Expr) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `relgrow fun target _ => do
    let hyps ← hs.mapM fun stx => elabTerm stx none
    prove core (← instantiateMVars target) (← hyps.mapM instantiateMVars)

scoped elab &"relgrow" "[" hs:term,* "]" : tactic =>
  tactic (fun t h => Grow.prove t h) hs.getElems

scoped elab &"relvgrow" "[" hs:term,* "]" : tactic =>
  tactic (fun t h => Grow.proveVec t h Grow.vecHook) hs.getElems

scoped elab &"relvgrow!" "[" hs:term,* "]" : tactic =>
  tactic (fun t h => Grow.proveVec t h (Grow.vecHookWith true)) hs.getElems

end

example {b : Bool} {x y z : Hy ℝ} (h : x ≲{b} y) (g : y ≲{false} z) :
    x^2 ≲{b} z^2 := by relgrow [h, g]

example {E : Type*} [NormedAddCommGroup E] {x y : Hy E} {z : Hy ℝ} {b : Bool}
    (h : ‖x‖ ≲{b} z) (g : ‖y‖ ≲{true} z) : ‖x + y‖ ≲{b} z := by
  relvgrow [h, g]

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.RelGrow
