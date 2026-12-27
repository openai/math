module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

@[expose] public section
/-!
# `growth_bound`: a tactic for uniform growth bounds

The goals are `K u f`, for `K` one of the four growth predicates
`Lin`, `Poly`, `ExpLin`, `Moderate`, ordered strongest to weakest.

* First generate a small list of facts `Lin u v` by peeling apart
  the **parameter** `u`, e.g. if it's `fun i => |x i| + ell (y i)`
  we get both `Lin u x` and `ExpLin u y`.
* Use backward chaining:
  * syntax-directed, e.g. to bound `f + g` it suffices to bound
    both. Use the same growth level where possible. (For example,
    to bound `exp f` by Moderate we need Poly on `f`.)
  * use local hypotheses of the form `K' v g`, with
    `K'` equal to or stronger than `K`, matching `f = g ∘ ?r`
    by Lean's default unification; it remains to prove
    a suitable bound on `v ∘ r`.

This tactic is heuristic: hypothesis use has a depth limit, we
cache failures even in the presence of cycles, and we don't reassociate
or normalize syntax (e.g. pushing casts). Goals should have no unresolved metavariables.
Local hypotheses are
used as-is, not forall-quantified. If having trouble, try
adding already reindexed hypotheses manually.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic


variable {α : Type*} {u v f g : α → ℝ}

theorem splitAdd (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : Lin u (fun i => f i + g i)) : Lin u f ∧ Lin u g :=
  ⟨h.of_le' (by simpa [abs_of_nonneg (hf _)] using hg),
   h.of_le' (by simpa [abs_of_nonneg (hg _)] using hf)⟩

theorem splitMax (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : Lin u (fun i => max (f i) (g i))) : Lin u f ∧ Lin u g :=
  ⟨h.of_le' (by simp [abs_of_nonneg (hf _)]),
   h.of_le' (by simp [abs_of_nonneg (hg _)])⟩

theorem ofAbs (f : α → ℝ) (h : Lin u (fun i => |f i|)) : Lin u f :=
  h.of_le (by simp)

theorem ellExp (h : ExpLin u f) : ExpLin u (fun i => ell (f i)) := h.ell.expLin
theorem ellMod (h : Moderate u f) : Moderate u (fun i => ell (f i)) := h.ell.moderate

theorem polyExp (h : Poly v f) (k : ExpLin u v) : ExpLin u f := by
  obtain ⟨P,p⟩ := h
  exact (k.abs.growth P).of_le' p

theorem polyMod (h : Poly v f) (k : Moderate u v) : Moderate u f := by
  obtain ⟨P,p⟩ := h
  exact (k.abs.growth P).of_le' p

theorem ofEll (f : α → ℝ) (h : Lin u (fun i => ell (f i))) : ExpLin u f := h

meta section
open Lean Meta

inductive K
| lin | poly | expLin | moderate
deriving BEq, Hashable, Ord, Inhabited

def K.name : K → Name
  | .lin => ``Lin
  | .poly => ``Poly
  | .expLin => ``ExpLin
  | .moderate => ``Moderate

def K.str : K → String
  | .lin => "lin"
  | .poly => "poly"
  | .expLin => "expLin"
  | .moderate => "moderate"

def K.le (a b : K) : Bool := compare a b != .gt

/-- Given target growth k, and a source v↦f of growth k' ≤ k,
returns (growth to weaken source to, growth required u↦v, composition lemma). -/
def bridge (k k' : K) : K × K × Name :=
  match k with
  | .lin => (.lin, .lin, ``Lin.mono)
  | .poly => (.poly, .poly, ``Poly.mono)
  | .expLin =>
    if k'.le .poly then (.poly, .expLin, ``polyExp)
    else (.expLin, .lin, ``ExpLin.mono)
  | .moderate =>
    if k'.le .poly then (.poly, .moderate, ``polyMod)
    else (.moderate, .poly, ``Moderate.mono)

def weaken (k k' : K) (h : Expr) : MetaM Expr :=
  if k == k' then pure h else mkAppM (k'.name.str k.str) #[h]

structure Target where
  k : K
  dom : Expr
  param : Expr
  f : Expr

def get? (t : Expr) : Option Target := do
  let .app (.app (.app (.const n _) dom) param) f := t.consumeMData.headBeta | none
  let k ← ([.lin,.poly,.expLin,.moderate] : List K).find? (·.name == n)
  return ⟨k,dom,param,f⟩

/-- Eta-expand with body beta-reduced. Return lambda and head name of body. -/
def exposeF (dom f : Expr) : MetaM (Expr × Name) :=
  withLocalDeclD `i dom fun i => do
    let b := (mkApp f i).headBeta.consumeMData
    return (← mkLambdaFVars #[i] b, b.getAppFn.constName?.getD .anonymous)

def appF (f i : Expr) : Expr := (mkApp f i).headBeta.consumeMData

def lastArg (dom f : Expr) (prev := false) : MetaM Expr :=
  withLocalDeclD `i dom fun i => do
    let mut b := appF f i
    if prev then
      let .app c _ := b | failure
      b := c
    let .app _ arg := b | failure
    mkLambdaFVars #[i] arg

def nonneg (dom f : Expr) : MetaM Expr :=
  withLocalDeclD `i dom fun i => do
    let p ← Mathlib.Meta.Positivity.proveNonneg (appF f i)
    mkLambdaFVars #[i] p

structure Fact where
  k : K
  f : Expr
  pf : Expr

def scan (dom : Expr) (fuel : Nat) (f proof : Expr) : MetaM (List Fact) := do
  Core.checkSystem "growth_bound"
  let base := [Fact.mk .lin f proof]
  let k+1 := fuel | return base
  let (_, head) ← exposeF dom f
  match head with
  | ``abs =>
    let x ← lastArg dom f
    let some p ← observing? (mkAppM ``ofAbs #[x, proof]) | return base
    return base ++ (← scan dom k x p)
  | ``ell =>
    let x ← lastArg dom f
    return base ++ [Fact.mk .expLin x (← mkAppM ``ofEll #[x, proof])]
  | ``HAdd.hAdd | ``Max.max =>
    let g ← lastArg dom f true
    let h ← lastArg dom f
    let some p ← observing? <| do
        mkAppM (if head == ``Max.max then ``splitMax else ``splitAdd)
          #[g, h, ← nonneg dom g, ← nonneg dom h, proof]
      | return base
    return base ++ (← scan dom k g (← mkAppM ``And.left #[p])) ++
      (← scan dom k h (← mkAppM ``And.right #[p]))
  | _ => return base

/-- Lemmas to try with `apply`, indexed on head of lambda body. -/
def rules (k : K) (n : Name) : List Name :=
  match n with
  | ``HAdd.hAdd => [k.name.str "add"]
  | ``HSub.hSub => [k.name.str "sub"]
  | ``Neg.neg => [k.name.str "neg"]
  | ``abs => [k.name.str "abs"]
  | ``Max.max => [k.name.str "max"]
  | ``Min.min => [k.name.str "min"]
  | ``ite => [k.name.str "ite"]
  | ``HMul.hMul =>
      if k == .lin then [``Lin.const_mul, ``Lin.mul_const] else [k.name.str "mul"]
  | ``HDiv.hDiv => [k.name.str "div_const"]
  | ``HPow.hPow => if k == .lin then [] else [k.name.str "pow"]
  | ``ell => [match k with
      | .lin => ``ExpLin.ell
      | .poly => ``Moderate.ell
      | .expLin => ``ellExp
      | .moderate => ``ellMod]
  | ``Real.exp => match k with
      | .expLin => [``Lin.exp]
      | .moderate => [``Poly.exp]
      | _ => []
  | ``Growth.eval => if k == .lin then [] else [k.name.str "growth"]
  | _ => []

structure Hyp extends Target where
  pf : Expr

/-- Try matching a local hypothesis, first as-is then by precomposition. -/
def reindex (dom f : Expr) (h : Hyp) : MetaM (Expr × Expr) := do
  if (← isDefEq dom h.dom) && (← isDefEq f h.f) then return (h.param, h.pf)
  let r ← mkFreshExprMVar (← mkArrow dom h.dom)
  withLocalDeclD `i dom fun i => do
    unless ← isDefEq (appF h.f (appF r i)) (appF f i) do failure
  let r ← instantiateMVars r
  if r.hasExprMVar then failure
  let v ← withLocalDeclD `i dom fun i =>
    mkLambdaFVars #[i] (appF h.param (appF r i))
  return (v, ← mkAppM (h.k.name.str "comp") #[h.pf, r])

structure Ctx where
  dom : Expr
  u : Expr
  facts : List Fact
  hyps : Array Hyp

initialize registerTraceClass `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.growth_bound_search

/-- Reducible equality suffices for matching; all uses of proofs are
checked against the full target before closing the user's goal. -/
def same (x y : Expr) : MetaM Bool := withReducibleAndInstances (isDefEq x y)

abbrev Cache := Std.HashMap (K × Expr) (Option Expr)
abbrev Solve := K → Expr → Nat → StateT Cache MetaM (Option Expr)

def tryRule (C : Ctx) (recall : Solve) (n : Name) (k : K) (f : Expr) (hdepth : Nat) :
    StateT Cache MetaM (Option Expr) := do
  let p ← mkFreshExprSyntheticOpaqueMVar (← mkAppM k.name #[C.u, f])
  let some gs ← liftM (m := MetaM) <| observing? (do
      withReducibleAndInstances <|
        p.mvarId!.apply (← mkConstWithFreshMVarLevels n))
    | return none
  for g in gs do
    let t ← instantiateMVars (← g.getType)
    let some t' := get? t | return none
    if t.hasExprMVar then return none
    unless ← same t'.param C.u do return none
    let some pf ← recall t'.k t'.f hdepth | return none
    unless ← isDefEq t (← inferType pf) do return none
    unless ← g.checkedAssign pf do return none
  let p ← instantiateMVars p
  if p.hasExprMVar then return none
  return some p

def core (C : Ctx) (recall : Solve) (k : K) (f : Expr) (head : Name) (hdepth : Nat) :
    StateT Cache MetaM (Option Expr) := do
  -- Constant functions
  if let .lam _ _ b _ := f then
    unless b.hasLooseBVars do
      return some (← mkAppM (k.name.str "const") #[C.u, b])
  -- Parameter projections
  for fact in C.facts do
    if fact.k.le k && (← same f fact.f) then
      return some (← weaken k fact.k fact.pf)
  -- Assumption
  for h in C.hyps do
    if h.k.le k && (← same C.dom h.dom) && (← same f h.f) && (← same C.u h.param) then
      return some (← weaken k h.k h.pf)
  -- Algebraic closure
  for n in rules k head do
    if let some p ← tryRule C recall n k f hdepth then return some p
  -- Assumption with reindexing and transitivity
  if hdepth != 0 then
    for h in C.hyps do
      if h.k.le k then
        if let some (v,h') ← liftM (m := MetaM) <| observing? <|
            withReducibleAndInstances (reindex C.dom f h) then
          let (mid, kin, rule) := bridge k h.k
          if let some p ← recall kin v (hdepth - 1) then
            return some (← mkAppM rule #[← weaken mid h.k h', p])
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.growth_bound_search] "failed: {k.name} _ {f}"
  return none

def solve (C : Ctx) (fuel : Nat) : Solve := fun k f hdepth => do
  Core.checkSystem "growth_bound"
  let fuel+1 := fuel | return none
  let (f, head) ← exposeF C.dom f
  if let some p := (← get)[(k,f)]? then return p
  modify (·.insert (k,f) none)
  let p ← core C (solve C fuel) k f head hdepth
  modify (·.insert (k,f) p)
  return p

def main (t : Expr) : MetaM (Option Expr) := do
  if t.hasExprMVar then return none
  let some t := get? t | return none
  let facts ← scan t.dom 32 t.param (← mkAppM ``Lin.refl #[t.param])
  let mut hyps := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let ty ← instantiateMVars d.type
      if !ty.hasExprMVar then
        if let some s := get? ty then hyps := hyps.push ⟨s,d.toExpr⟩
  let C := { dom := t.dom, u := t.param, facts, hyps := hyps.reverse }
  let some p ← (solve C 64 t.k t.f 4).run' ∅ | return none
  let p ← instantiateMVars p
  -- Don't return fresh metavariables from withNewMCtxDepth.
  if p.hasMVar then return none
  return some p

open Elab Tactic

/-- Prove a uniform growth bound (`Lin`, `Poly`, `ExpLin` or `Moderate`)
from other bounds in context plus algebraic closure rules. See module doc. -/
elab "growth_bound" : tactic => liftMetaTactic fun g => g.withContext do
  let some p ← withNewMCtxDepth (main (← instantiateMVars (← g.getType))) |
    throwError "growth_bound failed; try giving intermediate bounds via `have`"
  unless ← isDefEq (← g.getType) (← inferType p) do failure
  unless ← g.checkedAssign p do failure
  return []

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic
