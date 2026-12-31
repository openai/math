module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Pi
public meta import Lean.Meta.Tactic.Simp.Arith.Int.Simp

/-!
# Graded relations preserved by formulas

`PolyRel X R S` is a relation between families of ring elements in `R`
and single ring elements in `S`, closed under polynomial operations.
It can also have a weight, for proofs where homogeneity matters.

This file sets up a small tactic for proving such relations hold, by
applying lemmas about each operation/application. We use it heavily to
transport the Einstein formulas between rings, estimate their weights,
and pass derivatives through them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

@[expose] public section
set_option autoImplicit false

/-- Family-graded algebraic relation. -/
structure PolyRel (X R S : Type*) [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] where
  rel : ℤ → (X → R) → S → Prop
  zero : ∀ d, rel d (fun _ => 0) 0
  rat : ∀ q : ℚ, rel 0 (fun _ => algebraMap ℚ R q) (algebraMap ℚ S q)
  add : ∀ {d f g a b}, rel d f a → rel d g b → rel d (fun x => f x + g x) (a+b)
  mul : ∀ {d e f g a b}, rel d f a → rel e g b → rel (d+e) (fun x => f x * g x) (a*b)

namespace PolyRel
variable {X R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable (P : PolyRel X R S) {d : ℤ} {f g : X → R} {a b : S}

lemma cast {e : ℤ} (eq : d = e) (h : P.rel e f a) : P.rel d f a := eq ▸ h

lemma one : P.rel 0 (fun _ => 1) 1 := by simpa only [map_one] using P.rat 1

lemma neg (h : P.rel d f a) : P.rel d (fun x => -f x) (-a) := by
  simpa only [zero_add, map_neg, map_one, neg_one_mul] using P.mul (P.rat (-1)) h

lemma sub (h : P.rel d f a) (k : P.rel d g b) : P.rel d (fun x => f x - g x) (a-b) := by
  simpa only [← sub_eq_add_neg] using P.add h (P.neg k)

lemma ofNat (n : ℕ) [n.AtLeastTwo] :
    P.rel 0 (fun _ => ofNat(n)) ofNat(n) := by
  simpa only [map_ofNat] using P.rat ofNat(n)

lemma natCast (n : ℕ) : P.rel 0 (fun _ => ↑n) (↑n) := by
  simpa only [map_natCast] using P.rat ↑n

lemma pow (n : ℕ) (h : P.rel d f a) : P.rel (n*d) (fun x => f x ^ n) (a ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact P.one
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact P.mul ih h

lemma smul {e : ℤ} (h : P.rel d f a) (k : P.rel e g b) :
    P.rel (d+e) (fun x => f x • g x) (a • b) :=
  P.mul h k

lemma sum {ι : Type*} (s : Finset ι) {F : ι → X → R} {A : ι → S}
    (h : ∀ i, P.rel d (F i) (A i)) :
    P.rel d (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, A i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_hom_rel (P.zero _) fun i _ _ => P.add (h i)

lemma cond {q : Prop} [Decidable q] (h : P.rel d f a) (k : P.rel d g b) :
    P.rel d (fun x => if q then f x else g x) (if q then a else b) := by
  by_cases u : q
  · simpa only [ite_eq_left u] using h
  · simpa only [ite_eq_right u] using k

lemma sum1 {ι α : Type*} (s : Finset ι)
    {F : ι → X → α → R} {A : ι → α → S}
    (u : α)
    (h : ∀ i, P.rel d (fun x => F i x u) (A i u)) :
    P.rel d (fun x => (∑ i ∈ s, F i x) u) ((∑ i ∈ s, A i) u) := by
  simp only [Finset.sum_apply]
  exact P.sum s h

lemma sum2 {ι α β : Type*} (s : Finset ι)
    {F : ι → X → α → β → R} {A : ι → α → β → S}
    (u : α) (v : β)
    (h : ∀ i, P.rel d (fun x => F i x u v) (A i u v)) :
    P.rel d (fun x => (∑ i ∈ s, F i x) u v) ((∑ i ∈ s, A i) u v) := by
  simp only [Finset.sum_apply]
  exact P.sum s h

lemma sum3 {ι α β γ : Type*} (s : Finset ι)
    {F : ι → X → α → β → γ → R} {A : ι → α → β → γ → S}
    (u : α) (v : β) (w : γ)
    (h : ∀ i, P.rel d (fun x => F i x u v w) (A i u v w)) :
    P.rel d (fun x => (∑ i ∈ s, F i x) u v w) ((∑ i ∈ s, A i) u v w) := by
  simp only [Finset.sum_apply]
  exact P.sum s h

end PolyRel

end

public meta section
set_option autoImplicit false

open Lean Meta Elab Tactic

namespace PolyRel.Tactic

/-! The primary judgment is a scalar expression in an extra variable
and a scalar expression without it, related at some weight. We match
everything but the weight; then after rule application we infer missing
weights globally. No backtracking after an application succeeds (even
if the weight isn't going to work).
-/

private structure Goal where
  /-- `P.rel`. -/
  fn : Expr
  degree : Expr
  left : Expr
  right : Expr

private def parse? (e : Expr) : Option Goal := do
  let e := e.consumeMData
  unless e.isAppOfArity ``PolyRel.rel 11 do return ← none
  let .app (.app (.app fn d) f) a := e | none
  return ⟨fn, d, f, a⟩

/-- Head of the family body. Accept loose bound variables, for hints. -/
private def head (g : Goal) : Expr :=
  let e := g.left.consumeMData
  let e := if e.isLambda then e.bindingBody! else e
  e.headBeta.getAppFn.consumeMData

private def conclusion : Expr → Expr
  | .mdata _ e => conclusion e
  | .forallE _ _ b _ => conclusion b
  | e => e

private def localHints (hd : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for h in (← getLCtx) do
    unless h.isImplementationDetail do
      if let some g := parse? (conclusion (← instantiateMVars h.type)) then
        let k := head g
        if k == hd || (k.isConst && hd.isConstOf k.constName!) then
          out := out.push h.toExpr
  return out

private def globalHint (g : Goal) (hd : Expr) : MetaM (Option Name) := do
  let some n := hd.constName? | return none
  match n with
  | ``HAdd.hAdd | ``Add.add => return some ``PolyRel.add
  | ``HSub.hSub | ``Sub.sub => return some ``PolyRel.sub
  | ``HMul.hMul | ``Mul.mul => return some ``PolyRel.mul
  | ``Neg.neg => return some ``PolyRel.neg
  | ``HSMul.hSMul | ``SMul.smul => return some ``PolyRel.smul
  | ``HPow.hPow | ``Pow.pow => return some ``PolyRel.pow
  | ``Finset.sum =>
    return match g.right.headBeta.getAppNumArgs with
    | 6 => some ``PolyRel.sum1
    | 7 => some ``PolyRel.sum2
    | 8 => some ``PolyRel.sum3
    | _ => some ``PolyRel.sum
  | ``DFunLike.coe => return some ``PolyRel.rat
  | ``OfNat.ofNat =>
    let xs := g.right.headBeta.getAppArgs
    match xs[1]?.bind getRawNatValue? with
    | some 0 => return some ``PolyRel.zero
    | some 1 => return some ``PolyRel.one
    | _ => return some ``PolyRel.ofNat
  | ``Nat.cast | ``NatCast.natCast => return some ``PolyRel.natCast
  | ``ite => return some ``PolyRel.cond
  | _ =>
    let name := n.str "polyrel"
    let env ← getEnv
    -- For Mathlib operations, prefer the rules in this paper's extension namespace.
    let extensions :=
      `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Extensions
    return [extensions ++ name, name].find? env.contains

private structure St where
  /-- Integer metavariables (for assigning defaults). -/
  vars : Array MVarId := #[]
  /-- Weight equality goals, created by `tryHint`. -/
  eqs : Array MVarId := #[]
  /-- Unsolved subgoals from the traversal. -/
  leaves : Array MVarId := #[]

private def St.add (s t : St) : St :=
  ⟨s.vars ++ t.vars, s.eqs ++ t.eqs, s.leaves ++ t.leaves⟩

/-- Try weights already unified or direct assignment. Don't unify
subexpressions speculatively, e.g. `?d + ?e = 2+0`. -/
private def direct (l r : Expr) : MetaM Bool := do
  if l == r then return true
  if l.isMVar || r.isMVar || (!l.hasExprMVar && !r.hasExprMVar) then
    return ← isDefEqGuarded l r
  return false

private def tryHint (m : MVarId) (g : Goal) (hint : Expr) :
    MetaM (St × Array MVarId) := do
  let (xs, bis, c) ← forallMetaTelescope (← instantiateMVars (← inferType hint))
  let some h := parse? c | failure
  -- Match everything but the weight.
  unless ← isDefEq g.fn h.fn <&&> isDefEq g.left h.left <&&>
      isDefEq g.right h.right do failure
  let d ← instantiateMVars g.degree
  let e ← instantiateMVars h.degree
  let pf := mkAppN hint xs
  let eqs ← if ← direct d e then
    m.assign pf
    pure #[]
  else
    let eq ← mkFreshExprSyntheticOpaqueMVar (mkIntEq d e)
    let castFn := mkAppN
      (mkConst ``PolyRel.cast g.fn.getAppFn.constLevels!) g.fn.getAppArgs
    m.assign (mkApp6 castFn d g.left g.right e eq pf)
    pure #[eq.mvarId!]
  let mut vars := #[]
  let mut goals := #[]
  for x in xs, bi in bis do
    let i := x.mvarId!
    unless ← i.isAssignedOrDelayedAssigned do
      let t ← instantiateMVars (← i.getType)
      if bi.isInstImplicit then
        unless ← isDefEq x (← synthInstance t) do failure
      else if t.isConstOf ``Int then
        vars := vars.push i
      else
        i.setKind .syntheticOpaque
        goals := goals.push i
  return ({ vars, eqs }, goals)

-- Specific to Einstein.Input: split the flat slot index so weights of each slot
-- are explicit, and reduce projections/builders as needed.

private def slotOp : Name → Bool
  | .str `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp s =>
      ["mk", "g", "p", "q", "data", "a", "da", "lam", "f", "z", "dz"].contains s
  | .str `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Data s => ["mk", "a", "da", "lam", "f"].contains s
  | _ => false

private def reduceSlot (m : MVarId) (g : Goal) : MetaM MVarId := withDefault do
  let left ← withLocalDeclD `x g.fn.getAppArgs[0]! fun x => do
    let some v ← unfoldDefinition? (mkApp g.left x).headBeta | failure
    mkLambdaFVars #[x] (← whnfCore v)
  let some r ← unfoldDefinition? g.right.headBeta | failure
  m.change (mkApp3 g.fn g.degree left (← whnfCore r))

/-- Configuration hook to specialize the tactic. `first`, `last` may
supply additional hints, from looking at the goal's left and right.
With `flat`, default undetermined weights to 0 and skip slot splitting. -/
structure RelConfig where
  flat : Bool := false
  first : Expr → Expr → MetaM (Option Name) := fun _ _ => pure none
  last : Expr → Expr → MetaM (Option Name) := fun _ _ => pure none

private def step (cfg : RelConfig) (m : MVarId) (g : Goal) : MetaM (St × Array MVarId) := do
  let hd := head g
  for hint in ← localHints hd do
    if let some r ← observing? (tryHint m g hint) then return r
  if let some r ← useHint (cfg.first g.left g.right) then return r
  if let some r ← useHint (globalHint g hd) then return r
  if hd.constName?.any slotOp && hd.constName? == g.right.headBeta.getAppFn.constName? then
    if let some m' ← observing? (reduceSlot m g) then return ({}, #[m'])
  if let some r ← useHint (cfg.last g.left g.right) then return r
  return ({ leaves := #[m] }, #[])
where
  useHint hint? := do
    let some n ← hint? | return none
    let hint ← mkConstWithFreshMVarLevels n
    observing? (tryHint m g hint)

/-- Traverse matching rules. -/
private partial def visit (cfg : RelConfig) (m : MVarId) : MetaM St := withIncRecDepth do
  if ← m.isAssignedOrDelayedAssigned then return {}
  let t := (← instantiateMVars (← m.getType)).consumeMData
  let some g := parse? (conclusion t) | return { leaves := #[m] }
  if let .forallE _ ty _ _ := t then
    let (i, m) ← m.intro1P
    -- At slot indices, split immediately; downstream weights and reductions
    -- can then depend on which slot.
    if !cfg.flat && (ty.isConstOf `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.IdI || ty.isConstOf `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.IdD) then
      let mut s := ({} : St)
      for c in ← m.cases i do
        let nested := c.ctorName == some `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.IdI.data
        match nested, c.fields with
        | true, #[.fvar j] =>
          for t in ← c.mvarId.cases j do
            s := s.add (← visit cfg t.mvarId)
        | _, _ => s := s.add (← visit cfg c.mvarId)
      return s
    return ← visit cfg m
  let (s, goals) ← m.withContext (step cfg m g)
  goals.foldlM (fun acc i => do return acc.add (← visit cfg i)) s

/-! Weight inference.

Simple linear elimination. We prefer assignments obtained by isolating
an integer metavariable. If stuck we try structural unification and
lastly default variables to 0. This is just a heuristic: we still need
proofs of the weight equalities, so if e.g. underdetermination led to bad
choices, unsolved goals may remain.
-/

private def asLR (m : MVarId) : MetaM (Expr × Expr) := do
  let some (_, l, r) := (← instantiateMVars (← m.getType)).eq?
    | throwError "not an equality"
  return (l, r)

/-- Solve `p = 0` for `v`, when possible by exact division. -/
private def isolate (p : Int.Internal.Linear.Poly) (v : Nat) : Option Int.Internal.Linear.Poly := do
  let k := -(← coef p)
  divide p k
where
  coef
    | .num _ => none
    | .add k w p => if v == w ∧ k != 0 then some k else coef p
  divide : Int.Internal.Linear.Poly → Int → Option Int.Internal.Linear.Poly
    | .num c, k => if c % k == 0 then some (.num (c/k)) else none
    | .add c w p, k =>
      if v == w then divide p k
      else if c % k == 0 then (divide p k).map (.add (c/k) w) else none

/-- Fold casts of weights such as slot weights at known slot kinds. -/
private def prep (e : Expr) : MetaM Expr := do
  let e ← Core.betaReduce e
  if (e.find? (·.isConstOf ``Nat.cast)).isNone then return e
  Meta.transform e (pre := fun e => do
    let_expr Nat.cast α _ n := e | return .continue
    if α.isConstOf ``Int then
      if let some k ← getNatValue? (← whnf n) then
        let k' := mkIntLit k
        if ← isDefEq e k' then return .done k'
    return .continue)

/-- Try to eliminate a metavariable linearly. -/
private def elim (l r : Expr) : MetaM Unit := do
  let (e, xs) ← withNewMCtxDepth do
    Simp.Arith.Int.toLinearExpr (← prep (mkIntSub l r))
  let p := e.norm
  for i in [:xs.size] do
    let x := xs[i]!
    if x.isMVar then
      if let some rest := isolate p i then
        let rhs ← rest.denoteExpr (xs[·]!)
        if ← isDefEqGuarded x rhs then return

private def missing (s : St) : MetaM (Array MVarId) :=
  s.vars.filterM fun x => return !(← x.isAssignedOrDelayedAssigned)

private def inferWeights (s : St) : MetaM Unit := do
  for _ in [:s.vars.size] do
    let prev := (← missing s).size
    if prev == 0 then break
    scan fun l r => do unless ← direct l r do elim l r
    if (← missing s).size < prev then continue
    scan fun l r => discard <| isDefEqGuarded l r
    let xs ← missing s
    if xs.size < prev then continue
    if let some x := xs.back? then x.assign (mkIntLit 0)
where
  scan (f : Expr → Expr → MetaM Unit) : MetaM Unit := do
    for m in s.eqs do
      m.withContext do
        let (l, r) ← asLR m
        if l.hasExprMVar || r.hasExprMVar then f l r

private def proveWeight (m : MVarId) : MetaM Bool := m.withContext do
  let (l, r) ← asLR m
  if ← isDefEqGuarded l r then
    m.assign (← mkEqRefl l)
    return true
  let some (r, eq) ← Simp.Arith.Int.simpEq? (← prep (mkIntEq l r))
    | return false
  unless r.isConstOf ``True do return false
  m.assign (← mkOfEqTrue eq)
  return true

/-- Run the tactic. For usage/preconditions see `polyrel` below. -/
def runCore (cfg : RelConfig) (m : MVarId) : MetaM (List MVarId) :=
  Meta.withConfig (fun c => { c with ctxApprox := false, foApprox := false }) do
    let s ← withImplicit (visit cfg m)
    if cfg.flat then
      for x in ← missing s do x.assign (mkIntLit 0)
    else inferWeights s
    let left ← s.eqs.filterM fun e => return !(← proveWeight e)
    return (left ++ s.leaves).toList

/-- Prove a goal `P.rel d (fun x => ...) ...` by syntax-directed rule
application. Rules used are builtins (ring ops and finite sums),
`foo.polyrel` for applications headed by `foo`, and local hypotheses
concluding `P.rel ...`. Rules must use literal `PolyRel.rel`, may have
universally quantified variables; any implicit weights not fixed by
matching are inferred by simple linear arithmetic (any integer metavariables
are assumed to be weights). Leftover goals are returned.

Use with goals and hypotheses without metavariables. Pre-simplify as needed
(e.g. `simp only [Finset.sum_apply, Pi.add_apply, ...]`).
Hints are intended to be simple rules: matching and typeclass synthesis
should fix all variables except weights and premise proofs; premises should
be independent and strict progress. For instance, not designed to handle
dependent metavariable puzzles while inferring weights.
-/
scoped elab "polyrel" : tactic => liftMetaTactic (runCore {})

end PolyRel.Tactic

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
