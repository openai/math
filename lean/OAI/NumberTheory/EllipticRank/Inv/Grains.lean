module
public import OAI.NumberTheory.RankCircuits.Cash.Field
public import OAI.NumberTheory.EllipticRank.Inv.Grains.Chain
public meta import OAI.NumberTheory.EllipticRank.Inv.Grains.Solve

public meta section
namespace OAI.NumberTheory.EllipticRank.Grains
open Lean Meta OAI.NumberTheory.RankCircuits Cash Elab Tactic

declare_config_elab config Params

def prove (goal chain : Expr) (cfg : Params) (extras : Array Expr)
    (ambient : Bool) (toUnfold : NameSet) : MetaM Expr :=
  withNewMCtxDepth do
    unless ← isProp goal do throwError "grains: expected proposition"
    let r : Parse.Reduce := { zeta := cfg.zeta, expand := 64, «unfold» := toUnfold }
    let neg := mkApp (mkConst ``Not) goal
    let x := Expr.fvar (← mkFreshFVarId)
    let mut cs := (← Parse.gather r neg x).1
    for e in extras do
      let type ← instantiateMVars (← inferType e)
      cs := (← Parse.gather r type e cs).1
    if ambient then cs := cs ++ (← Cash.locals r)
    let b ← Cash.select r (some (mkConst ``Real)) #[]
    let collect : Parse.M Chain := do
      let c ← parseChain chain
      discard <| Parse.addAll cs
      Parse.flush
      return c
    let (c,s) ← (collect b).run {}
    trace[grains] "atoms {s.atoms}"
    let some cert ← search c s cfg | throwError "grains failed; try trace.grains"
    let pf := Build.finish ⟨b.toBase, s.atoms⟩ cert.pf
    let pf := Lean.ShareCommon.shareCommon pf

    let pf := mkApp2 (mkConst ``Classical.byContradiction) goal
      (mkLambda `h .default neg (pf.abstract #[x]))
    unless ← processPostponed false do throwError "grains: unresolved universes"
    let pf ← instantiateMVars pf
    if ← hasAssignableMVar pf then throwError "grains: unresolved metavariables"
    return pf

open Lean.Parser.Tactic

/-- `grains chain [h1,h2]` tries proving an arithmetic comparison (or False)
by contradiction, parsing indicated facts (default none). To also gather
from locals write `grains chain * [h1,...]`. Optional trailing
`unfold [names]`.

`chain` should prove `Grain 100 [(x,1),(y,30)]` etc., i.e.
a list of scales and spacing exponents, starting at base literal
2..10^15. That example means `(100:ℕ)^1 ≤ x`, `x^30 ≤ y`
(new entry raised to next entry's exponent is ≤ next entry).
The type needs literal syntax; scales should remain atomic under
`cash` parser (casts from ℕ fine), match usage defeq reducible/instances
with identical head and arity.

Parses goals/hyps like `cash`, over ℝ; can also handle ℕ and ℤ.
Good for inequalities linear over rational expressions in scales,
with numeric powers (up to 1048576; also degree & size limits, see Cash.Parse)
and denominators positive purely by scale spacing. Normalizes with
the cash sparse polynomial engine and clears scale inverses. Uses
heuristic Fourier-Motzkin with polynomials in scales as coefficients;
sign determination matches monomials by scale separations. Also tries
a round of products among input constraints if external (=non-scale)
monomial products appear, and rudimentary splitting of clauses (e.g.
for max and abs). Can get confused by weak spacing: e.g., 2*x^30-y
has ambiguous sign in example spacing above.

Options `grains (products := 1) (fm := 400) (splits := 16) chain`
control product rounds, FM fuel, branch fuel respectively.
`-zeta` to not unfold local lets (except inside defeq).
`trace.grains` and `trace.grains.fm` available for debugging.
-/
syntax (name := tacticGrains) &"grains " optConfig term:max (" *")?
  (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? : tactic

elab_rules : tactic
 | `(tactic| grains $c:optConfig $h $[*%$a]? $[[$ts,*]]? $[unfold [$ds,*]]?) =>
    closeMainGoalUsing ``tacticGrains fun goal _ => do
      let cfg ← config c
      let chain ← elabTerm h none
      let extras ← (ts.map (·.getElems) |>.getD #[]).mapM fun t => elabTerm t none
      let un ← resolveUnfold (ds.map (·.getElems) |>.getD #[])
      prove (← instantiateMVars goal) (← instantiateMVars chain)
        cfg (← extras.mapM instantiateMVars) a.isSome un

end OAI.NumberTheory.EllipticRank.Grains
