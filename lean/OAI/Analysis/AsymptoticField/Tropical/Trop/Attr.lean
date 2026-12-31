module

public import Mathlib.Basic.Real.Basic
public meta import Lean.Meta
public meta import Lean.Elab.Tactic


namespace OAI.Analysis.AsymptoticField

@[expose] public section
namespace Tropical.Trop

/-- Indicate a trigger in a `trop_rule`. -/
abbrev Trigger (_x : ℝ) (fact : Prop) := fact

/-- Mark disjunctive facts as lower priority for case-splitting. -/
def Defer (fact : Prop) := fact

end Tropical.Trop
end

public meta section
namespace Tropical.Trop.Internal
open Lean Meta

/-- Reducible WHNF, but stop at class fields. -/
def head (e : Expr) : MetaM Expr := withReducible do
  let env ← getEnv
  whnfHeadPred e fun r => do
    if let some f := r.getAppFn.constName? then
      if let some i := env.getProjectionStructureName? f then
        return !isClass env i
    return true

inductive Sym where
  | wild
  | const (n : Name)
  | proj (n : Name) (i : Nat)
  deriving BEq, Hashable, Inhabited

def symbol (e : Expr) : Sym := match e.getAppFn with
  | .const n _ => .const n
  | .proj n i _ => .proj n i
  | _ => .wild

abbrev Key := Sym × Sym

/-- Also WHNF the last argument. -/
def head₂ (e : Expr) : MetaM Expr := do
  match ← head e with
  | .app f x => return mkApp f (← head x)
  | e => return e

def key (headExpr : Expr) : Key :=
  (symbol headExpr, if headExpr.isApp then symbol headExpr.appArg! else .wild)

def trigger (conclusion : Expr) : MetaM Expr :=
  match_expr conclusion with
  | Trigger x _ => pure x
  | LE.le _ _ x _ => pure x
  | LT.lt _ _ x _ => pure x
  | Eq _ x _ => pure x
  | Ne _ x _ => pure x
  | _ => throwError "trop_rule: expected a real comparison or Trop.Trigger"

structure Entry where
  theoremName : Name
  fallback? : Option Name
  mode : Name
  deriving Inhabited

abbrev Registry := Std.HashMap Key (Array Entry)

initialize registry : SimpleScopedEnvExtension (Key × Entry) Registry ←
  registerSimpleScopedEnvExtension {
    initial := ∅
    addEntry := fun m (k, r) => m.alter k fun rs => some ((rs.getD #[]).push r)
  }

/-- Register facts for the tropical solver. Optional identifier is a mode.
Optional `(else := lem)` specifies a fallback rule on the same key.
See `OAI.Analysis.AsymptoticField.Tropical.Trop.Attr`. -/
syntax (name := tropRule) &"trop_rule" (ppSpace ident)? (" (" "else" " := " ident ")")? : attr

private def ruleKey (decl : Name) : MetaM Key := do
  forallTelescope (← getConstInfo decl).type fun _ c => do
    let t ← trigger c
    unless ← isDefEq (← inferType t) (mkConst ``Real) do
      throwError "trop_rule: expected a trigger of type ℝ"
    let k := key (← head₂ t)
    if k.1 == .wild then
      throwError "trop_rule: expected constant or projection head after reducible WHNF"
    return k

initialize registerBuiltinAttribute {
  name := `tropRule
  descr := "Register facts for the tropical solver."
  add := fun decl stx kind => MetaM.run' do
    let `(attr| trop_rule $[$mode:ident]? $[(else := $lem:ident)]?) := stx
      | throwError "invalid trop_rule"
    let m := (mode.map (·.getId.eraseMacroScopes)).getD .anonymous
    let k ← ruleKey decl
    let fallback? ← lem.mapM fun stx => do
      let thm ← Elab.realizeGlobalConstNoOverloadWithInfo stx
      if k != (← ruleKey thm) then
        throwError "trop_rule: expected same key in fallback rule"
      return thm
    registry.add (k, ⟨decl, fallback?, m⟩) kind
}

end Tropical.Trop.Internal

end

end OAI.Analysis.AsymptoticField
