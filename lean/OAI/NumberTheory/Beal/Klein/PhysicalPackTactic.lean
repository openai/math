module

public meta import Lean.Elab.Tactic.ElabTerm
public import OAI.NumberTheory.Beal.Klein.PhysicalPackSurd
public import OAI.NumberTheory.Beal.Klein.Definitions

/-!
# Reification helper for the packing trick
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Pack

@[expose] public section

/-- Step for exponent width ≤ n. -/
def deg (n : ℕ) : Step := .place n 1 []

/-- No digit: exponent plus dot product with previous exponents is constant. -/
def skip (w : List ℕ) : Step := .place 0 1 w

/-- Three variables; homogeneous, exponent widths ≤ n. -/
def ternary (n bits : ℕ) : Plan := ⟨[deg n, deg n, skip [1,1]], 2 ^ bits⟩

def env (xs : List ℝ) (i : ℕ) := xs.getD i 0

def vec (v : Vec ℝ) : List ℝ := [v.x, v.y, v.z]

def mat (m : Mat ℝ) : List ℝ := vec m.a ++ vec m.b ++ vec m.c

def form (a : Form ℝ) : List ℝ :=
  [a.xxxx, a.xxxy, a.xxxz, a.xxyy, a.xxyz, a.xxzz, a.xyyy, a.xyyz, a.xyzz, a.xzzz,
    a.yyyy, a.yyyz, a.yyzz, a.yzzz, a.zzzz]

end

open Lean Meta Elab Tactic
meta section

private def toAtoms : Nat → Expr → MetaM (List Expr)
  | 0, _ => throwError "too many variables"
  | fuel+1, xs => do
    match_expr ← whnf xs with
    | List.nil _ => return []
    | List.cons _ x ys => return x :: (← toAtoms fuel ys)
    | _ => throwError "not reducible to list"

private abbrev M := StateT (Std.HashMap Expr Expr) MetaM

private def reify (xs : List Expr) : Nat → Expr → M Expr
  | 0, _ => throwError "reification too deep"
  | fuel+1, e => do
    if let some r := (← get)[e]? then return r
    let recFn := reify xs fuel
    let e' ← whnfCore e
    let r ←
      if e != e' then recFn e'
      else if let some n := e.nat? then pure (mkApp (mkConst ``E.num) (mkRawNatLit n))
      else
        match_expr e with
        | Neg.neg _ _ a => pure (mkApp (mkConst ``E.neg) (← recFn a))
        | HAdd.hAdd _ _ _ _ a b => pure (mkApp2 (mkConst ``E.add) (← recFn a) (← recFn b))
        | HSub.hSub _ _ _ _ a b => pure (mkApp2 (mkConst ``E.sub) (← recFn a) (← recFn b))
        | HMul.hMul _ _ _ _ a b => pure (mkApp2 (mkConst ``E.mul) (← recFn a) (← recFn b))
        | HPow.hPow _ _ _ _ a n => pure (mkApp2 (mkConst ``E.pow) (← recFn a) n)

        | Real.sqrt n =>
          unless n.nat? == some 108 do throwError "expected √108"
          pure (mkConst ``E.radical)
        | HDiv.hDiv _ _ _ _ a b =>
          let num ← recFn a
          match_expr ← recFn b with
          | E.radical => pure (mkApp (mkConst ``E.divR) num)
          | E.num n =>
            let some (k+1) := n.rawNatLit? | throwError "expected positive denominator"
            pure (mkApp2 (mkConst ``E.divN) num (mkRawNatLit k))
          | _ => throwError "unsupported denominator"
        | _ =>
          if let some d ← unfoldDefinition? e then recFn d
          else
            let some (_, i) ← xs.zipIdx.findM? (fun (x,_) => isDefEq e x)
              | throwError "unrecognized atom {e}"
            pure (mkApp (mkConst ``E.var) (mkRawNatLit i))
    modify (·.insert e r)
    return r

private def prove (xs : List Expr) (env plan : Expr) : Nat → Expr → Expr → M Expr
  | 0, _, _ => throwError "goal structure too deep"
  | fuel+1, lhs, rhs => do
    let type ← whnf (← inferType lhs)
    if type.isConstOf ``Real then
      return mkAppN (mkConst ``E.equal)
        #[plan, env, ← reify xs 512 lhs, ← reify xs 512 rhs, ← mkEqRefl (mkConst ``Bool.true)]
    let some name := type.getAppFn.constName? | throwError "expected a structure over ℝ"
    let fields := getStructureFields (← getEnv) name
    if fields.isEmpty then throwError "unsupported structure {type}"
    let mut r := mkApp2 (mkAppN (mkConst (name ++ `ext)) type.getAppArgs) lhs rhs
    for i in [:fields.size] do
      r := mkApp r (← prove xs env plan fuel (.proj name i lhs) (.proj name i rhs))
    return r

/-- Close a real (or Vec/Mat/etc.) equality via packing; arguments are a list
of all real variables (plain fvars or projections) and a packing plan.
Use only on true identities with valid plans (including base larger than
the unsigned coefficient masses) and moderate estimated packing sizes
(< a few million bits). Failures may look like kernel type errors. -/
elab "quartic_pack " xs:term:max p:term:max : tactic =>
  withMainContext <| closeMainGoalUsing `quartic_pack fun goal _ => do
    let xs ← elabTermEnsuringType xs (← mkAppM ``List #[mkConst ``Real])
    let plan ← elabTermEnsuringType p (mkConst ``Plan)
    let goal ← instantiateMVars goal
    let some (_, lhs, rhs) := (← whnf goal).eq? | throwError "expected equality"
    let xs ← instantiateMVars xs
    let proof ← withConfig (fun c => {c with proj := .yesWithDelta}) do
      let atoms ← toAtoms 128 xs
      (prove atoms (mkApp (mkConst ``env) xs) (← instantiateMVars plan) 8 lhs rhs).run' ∅
    -- Kernel-check directly via auxiliary lemma (as in PackedRing);
    -- `zetaDelta` avoids also doing the computation via Meta defeq.
    withOptions (Elab.async.set · false) do
      commitIfNoEx do mkAuxTheorem goal proof (zetaDelta := true)

end
end OAI.NumberTheory.Beal.Klein.Pack
