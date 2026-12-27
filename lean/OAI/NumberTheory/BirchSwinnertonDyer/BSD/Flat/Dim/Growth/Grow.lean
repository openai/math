module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Abig.Abig

/-!
# Growth tactic

See `grow` below.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Dim.Growth

open Filter in
public lemma andEvent (a b : ℕ → Prop)
    (h : ∀ᶠ n in large, a n) (k : ∀ᶠ n in large, b n) :
    ∀ᶠ n in large, a n ∧ b n := h.and k

open Lean Meta Elab Tactic

meta section

private def builtinDefs : Array Name := #[
  ``powS,``hpow,``Params.h,``Params.N,``Params.T,``Params.P,``Params.E,``Params.S,
  ``Params.rW,``Params.rLo,``Params.rHi,``Params.w,``Params.q,``Params.Q,``Params.H,
  ``Params.D,``Params.M,``Params.B,``Params.tiny
]

/-- Normalize argument syntax. -/
private def prep (unfold : Array Name) (e : Expr) : MetaM Expr := do
  Core.transform e (pre := pre) (post := post)
where
  pre (e : Expr) : MetaM TransformStep := do
    if e.isHeadBetaTarget then return .visit e.headBeta
    match e with
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | .mdata _ b => return .visit b
    | .fvar f =>
      if let some v ← f.getValue? then return .visit (← instantiateMVars v)
    | .const n us =>
      if unfold.contains n then
        let .defnInfo info ← getConstInfo n | throwError "grow: can't unfold {n}"
        return .visit (info.value.instantiateLevelParams info.levelParams us)
    | _ => pure ()
    return .continue
  post (e : Expr) : MetaM TransformStep := do
    if e.isHeadBetaTarget then return .visit e.headBeta
    if let some n := e.getAppFn.constName? then
      if let some p ← getProjectionFnInfo? n then
        if !p.fromClass && e.getAppNumArgs > p.numParams then
          let xs := e.getAppArgs
          let s := xs[p.numParams]!
          if s.isAppOf p.ctorName && s.getAppNumArgs > p.numParams + p.i then
            return .visit (mkAppN (s.getArg! (p.numParams+p.i))
              (xs.extract (p.numParams+1)))
    return .continue

private structure Cmp where
  sort : SortTag
  x : Expr
  y : Expr
  eq : Bool
  strict : Bool

private def getCmp? (t : Expr) : Option Cmp := do
  let eq := t.isAppOfArity ``Eq 3
  let reverse := t.isAppOfArity ``GT.gt 4 || t.isAppOfArity ``GE.ge 4
  guard (eq || reverse || t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4)
  let a := t.appFn!.appArg!
  let b := t.appArg!
  let strict := t.isAppOf ``LT.lt || t.isAppOf ``GT.gt
  let sort ← SortTag.of? (t.getArg! 0)
  let (x,y) := if reverse then (b,a) else (a,b)
  return {sort,x,y,eq,strict}

private partial def rowInput (t pf : Expr) : ScalarM Unit := Core.withIncRecDepth do
  Core.checkSystem "grow"
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    rowInput a (call ``And.left #[a,b,pf])
    rowInput b (call ``And.right #[a,b,pf])
  else if let some c := getCmp? t then
    hypScalar c.sort c.x c.y c.eq c.strict pf

private def ppPoly : Poly → MessageData
  | .cn c => m!"{toString c}"
  | .tm c m t _ =>
    let coeff := if c == 1 then m!"" else m!"{toString c}·"
    let head := coeff ++ MessageData.joinSep (m.xs.map (fun x => m!"({x.e})")) "*"
    if t == 0 then head else m!"{head} + {ppPoly t}"

private def ppLin : LC → MessageData
  | .cn c => ppPoly c
  | .tm c a t _ =>
    let coeff := if c == 1 then m!"" else m!"({ppPoly c})·"
    let head := m!"{coeff}[{a.f}]"
    if t == .cn 0 then head else m!"{head} +\n {ppLin t}"

private def solveCmp (f g : Node) (strict : Bool) : GrowM Expr := do
  if let some p ← cmp? f g strict then return p
  let valGap := (g.low.lin - f.up.lin).p
  let top := f.top
  let bot := g.bot
  let logGap := if let (some t,some b) := (top,bot) then ppLin (b.lin-t.lin).p
    else if top.isNone then m!"(log upper unknown)" else m!"(log lower unknown)"
  let op := if strict then "<" else "≤"
  throwError "grow: couldn't show eventual\n  ({f.f}) {op} ({g.f})\nvalue gap lower bound:\n {ppLin valGap}\nlog₂ gap lower bound:\n {logGap}"

/-- Solve eventual claims. t may contain free bvar 0. -/
private partial def solve (A : Anchors) (t : Expr) : GrowM Expr :=
  Core.withIncRecDepth do
  Core.checkSystem "grow"
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    return call ``andEvent #[close a,close b, ← solve A a, ← solve A b]
  if let some c := getCmp? t then
    if c.sort == .nat then
      let f ← parseFn A c.x
      let g ← parseFn A c.y
      let p ← solveCmp f g c.strict
      if c.eq then return call ``L.both #[f.f,g.f,p, ← solveCmp g f false]
      return p
  if t.isAppOfArity ``Dvd.dvd 4 && (t.getArg! 0).isConstOf ``Nat then
    let f ← parseFn A t.appFn!.appArg!
    let g ← parseFn A t.appArg!
    let (some a,some b) := (f.dyad,g.dyad)
      | throwError "grow: both sides of ∣ should be powers of two"
    return dvdProof f g a b (← solveCmp f g false)
  if t.isAppOfArity ``Exists 2 then
    -- ∃ k, f n = 2^k
    if let .lam _ _ b _ := t.appArg! then
      if b.isAppOfArity ``Eq 3 && (b.getArg! 0).isConstOf ``Nat then
        let x := b.appFn!.appArg!
        if !x.hasLooseBVar 0 then
          let f ← parseFn A (x.lowerLooseBVars 1 1)
          if let some p := f.dyad then return p
          else throwError "grow: couldn't show power of two"
  throwError "grow: unexpected comparison goal"

private def run (g : MVarId) (unfold : Array Name) (proofs : Array Expr) : MetaM Unit :=
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOfArity ``Filter.Eventually 3 && (t.getArg! 0).isConstOf ``Nat do
      throwError "grow: expected eventuality on ℕ"
    if t.hasExprMVar then throwError "grow: target has metavariables"
    let body ← prep unfold (mkApp (t.getArg! 1) arg)
    let mut rows := #[]
    for pf in proofs do
      if pf.hasMVar then continue
      let t' := (← instantiateMVars (← inferType pf)).consumeMData
      -- Don't preprocess irrelevant syntax.
      if t'.hasMVar || (!(t'.isAppOf ``And) && (getCmp? t').isNone) then continue
      let t' ← prep unfold t'
      if !t'.hasMVar then rows := rows.push (t',pf)
    let m : ScalarM Expr := do
      for (t',pf) in rows do rowInput t' pf
      (do solve (← init) body : GrowM Expr).run' {}
    let pf ← m.run' {}
    let pf := Lean.ShareCommon.shareCommon pf
    unless ← withDefault <| isDefEq t (← inferType pf) do
      throwError "grow: result type mismatch"
    unless ← g.checkedAssign pf do throwError "grow: assignment failed"

/--
`grow` proves goals `∀ᶠ n in large, ...` where the body is a comparison
`=, ≤, <` (or reversed) of **natural numbers**. Also supports divisibility
of powers of two and goals `∃ k : ℕ, f n = 2^k`, and conjunctions. In
an `abegin` proof, can use on pointwise goals (implicit `abig`).

Syntax:
* `grow`, `grow [defs, to, unfold]`. Always unfolds the basic scale parameters
  (defs in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/Params.lean`, e.g. p.E, p.T).
* Optional `using [additional facts]` on scalar parameters.
* `grow only ...` to omit context facts.

Designed for:
* Growth gaps (ratio going to infinity)
* Exact comparisons of powers of two, including computing their degree

Supports constants, +, -, *, /, ^constant, constant^, min, max, Nat.log2,
logS. Heuristic. Maintains direct estimates by linear forms; estimates Logs
(base-2 exponents) also by linear forms. Can handle nested exponentials!
Exponential/poly gaps are good. E.g. `p.T * p.P * n < p.S` with assumption
`0<a`. Doesn't try general ring equalities or reasoning by cases.
If trouble with a tight comparison try arranging same syntax for cancellation
of shared terms (including association of products); or prove using separate
comparisons (e.g., `trop` + `grow`).

Only uses context for scalar arithmetic, e.g. comparisons in ℚ, ℕ on the
coefficients (independent of n). Can usually handle linear inequalities
and reasoning about signs (e.g., variables like a,k in individual intervals).
Not complete. Hypotheses in context should syntactically be comparisons with
type ℚ, ℤ or ℕ (or conjunctions); e.g. use `0 < a ∧ a < 1/10000`, not
membership notation.

Diagnostics on failure include rough gaps ("lower bound" means a lower
estimate the solver tried to show was positive/nonnegative; no certification
of diagnostics themselves). To aid reading them:
* The log₂ gap approach only applies using strictly positive RHS (left
  side may be zero). Exponential comparison directly, no logs at zero.
* `L.npowH` is the basis function `2^n`, `L.npow k` is `n^k`.
* Symbolic reciprocals are generally treated as opaque in the
  coefficients, e.g. an exponent `n/d` may require a hint
  `0 < (d:ℚ)⁻¹`. Can handle constant rational divisors. Use
  decimal literals or fractions like `1/10^5` (as opposed to zpow).
* `using [...]` is on the OUTER context of `abegin`, like `abig`.
  All caveats for `abig` apply.

Like many arithmetic tactics assumes standard operations and instances
throughout. May produce bad proof (kernel error) otherwise. Don't use with
huge numerals, expressions or closed powers, or unfold recursive defs.
-/
syntax (name := growTac) &"grow" (&" only")? (" [" ident,* "]")?
  (" using " "[" term,* "]")? : tactic

@[tactic growTac]
public def elabGrow : Tactic := fun stx => do
  let `(tactic| grow $[only%$only]? $[[$ds,*]]? $[using [$hs,*]]?) := stx
    | throwUnsupportedSyntax
  unless (← getMainTarget).isAppOf ``Filter.Eventually do
    evalTactic (← `(tactic| abig))
  withMainContext do
    let moreDefs ← (ds.map (·.getElems) |>.getD #[]).mapM fun id =>
      realizeGlobalConstNoOverloadWithInfo id
    let more ← (hs.map (·.getElems) |>.getD #[]).mapM fun h =>
      elabTerm h none >>= instantiateMVars
    let ps ← if only.isSome then pure more else pure ((← getLocalHyps) ++ more)
    liftMetaFinishingTactic fun g => run g (builtinDefs ++ moreDefs) ps

end
end BSD.Flat.Dim.Growth

open Filter BSD.Flat.Dim in
example (k c s : ℕ) (a : ℚ) (hk : 0 < k) (ha : 0 < a ∧ a < 0.001) :
    ∀ᶠ n in large, let p : Params := ⟨k,a,s,c,n⟩
      p.H ∣ p.D / p.T ∧
      p.M * (p.h+1)^k + p.B < p.E ∧
      p.T * p.P * n < p.S ∧
      2^(k*hpow n (1-a)) < p.N := by
  grow

end OAI.NumberTheory.BirchSwinnertonDyer
