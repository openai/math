module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Local

/-!
# Convenience tactics for locality

* `local_pred% k P`: type for locality of a multi-argument predicate.
* `local_fields`: unfold a Prop structure for locality.
* `uswap h`: use hypothesis modulo Ev-equalities in arguments, via locality.

```
structure Foo (a b c : Hy ℕ) : Prop where
  lim : Std 5 a
  rel : Ev (a + b = c)

@[local_rule]
theorem foo_local : local_pred% 5 Foo := by
  local_fields
  show_local

example (x y z : Hy ℕ) (h : Foo x y z) (e : Ev (x = y)) : Foo y x z := by
  uswap h
  filter_upwards [e] with i e
  rw [e]
```

`uswap` is especially intended for predicates with matching `local_rule`.
Without this, locality of an inlined predicate may need to be shown
repeatedly in different proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools

set_option autoImplicit false
public meta section

open Lean Meta Elab Tactic
open scoped LocalTactic

/-! ## Forming tuples of families -/

private def withIdx {α} (f : Expr → MetaM α) : MetaM α :=
  withLocalDecl `i .instImplicit (mkConst ``UIdx) f

-- Nonempty right-associated tuple.

private def associate (join : Name) (xs : Array Expr) : MetaM Expr := do
  let some x := xs.back? | throwError "Expected a nonempty tuple"
  xs.pop.foldrM (init := x) fun a b => mkAppM join #[a, b]

private def coords (fst snd : Name) (n : Nat) (x : Expr) : MetaM (Array Expr) := do
  let mut r := #[]
  let mut tail := x
  for _ in [:n-1] do
    r := r.push (← mkAppM fst #[tail])
    tail ← mkAppM snd #[tail]
  return r.push tail

-- Given types `[Family α₁, ..., Family αₙ]`, return the product family of types.

private def tupleType (ts : Array Expr) : MetaM Expr :=
  withIdx fun i => do
    let args ← ts.mapM fun t => do
      if let .forallE _ d b _ ← whnf t then
        if ← isDefEq d (mkConst ``UIdx) then
          return b.instantiate1 i
      throwError "Not a family type: {t}"
    mkLambdaFVars #[i] (← associate ``Prod args)

private def tuple (xs : Array Expr) : MetaM Expr :=
  if h : xs.size = 1 then return xs[0]
  else withIdx fun i => do
    mkLambdaFVars #[i] (← associate ``Prod.mk (xs.map (·.beta #[i])))

-- Type `Local k (fun z => b ...)`, applying `b` to families extracted from `z`.

private def localType (k : Expr) (ts : Array Expr) (b : Array Expr → Expr) : MetaM Expr := do
  let a ← tupleType ts
  let p ← withLocalDeclD `z (← mkAppM ``Family #[a]) fun z => do
    let args ← withIdx fun i => do
      (← coords ``Prod.fst ``Prod.snd ts.size (mkApp z i)).mapM (mkLambdaFVars #[i])
    mkLambdaFVars #[z] (b args)
  check p
  mkAppOptM ``Local #[a, k, p]

/-- `local_pred% k P` elaborates to

`Local k (fun z : Hy (α × β × ...) => P z.1 z.2.1 ...)`

when `P` is a predicate of one or more (independent) family arguments.
Convenient to state locality rules.
-/
scoped elab:max "local_pred% " k:term:max ppSpace pred:term:max : term => do
  let k ← Term.withSynthesize <| Term.elabTermEnsuringType k (mkConst ``Nat)
  let p ← Term.withSynthesize <| Term.elabTerm pred none
  let p ← instantiateMVars p
  let ts ← forallTelescopeReducing (← inferType p) fun xs _ => do
    let ts ← (xs.mapM inferType : MetaM _)
    if ts.any (fun t => (t.abstract xs).hasLooseBVars) then
      throwError "Expected independent arguments"
    return ts
  localType (← instantiateMVars k) ts p.beta

/-! ## Exposing fields -/

-- Replace a structure by a conjunction of its fields; return the conjunction
-- and the proof of equivalence.

private def fields (q : Expr) : MetaM (Expr × Expr) := do
  let r ← whnf q
  let .const n ls := r.getAppFn | throwError "Not a structure: {q}"
  let some info := getStructureInfo? (← getEnv) n | throwError "Not a structure: {q}"
  let [ctor] := (← getConstInfoInduct n).ctors | failure
  let useParams (c : Name) := mkAppN (mkConst c ls) r.getAppArgs
  let build := useParams ctor
  let fs ← forallTelescope (← inferType build) fun xs _ => do
    let fs ← xs.mapM inferType
    if fs.any (fun t => (t.abstract xs).hasLooseBVars) then
      throwError "Expected independent fields"
    (fs.mapM Core.betaReduce : CoreM _)
  let p ← associate ``And fs
  let fwd ← withLocalDeclD `h p fun h => do
    let xs ← coords ``And.left ``And.right fs.size h
    mkLambdaFVars #[h] (mkAppN build xs)
  let bwd ← withLocalDeclD `h q fun h => do
    let xs ← (Array.range fs.size).mapM fun i => do
      let some c := info.getProjFn? i | failure
      return mkApp (useParams c) h
    mkLambdaFVars #[h] (← associate ``And.intro xs)
  return (p, ← mkAppM ``Iff.intro #[fwd, bwd])

/-- With goal `Local k (fun z => Foo ...)` for a structure `Foo` in Prop,
reduce to locality of the conjunction of fields. Follow by e.g. `show_local`.
Requires a nonempty field list with no dependencies among fields.
-/
scoped elab &"local_fields" : tactic => liftMetaTactic fun g => g.withContext do
  let mut t ← instantiateMVars (← g.getType)
  if t.isAppOf ``Local₂ then
    t := (← unfoldDefinition? t).getD t
  let (``Local, #[a, k, q]) := t.getAppFnArgs | throwError "Not a locality goal"
  let (p, e) ← withLocalDeclD `z (← mkAppM ``Family #[a]) fun z => do
    let (b, d) ← fields (q.beta #[z])
    return (← mkLambdaFVars #[z] b, ← mkLambdaFVars #[z] d)
  check e
  let h ← mkFreshExprSyntheticOpaqueMVar (mkApp3 t.getAppFn a k p) (← g.getTag)
  g.assignIfDefEq (← mkAppOptM ``Local.of_iff #[k, a, p, q, h, e])
  return [h.mvarId!]

/-! ## Congruence -/

private def swap (g : MVarId) (h : Expr) : MetaM (MVarId × MVarId) := do
  let x := (← instantiateMVars (← inferType h)).headBeta.consumeMData
  let y := (← instantiateMVars (← g.getType)).headBeta.consumeMData
  if x.hasExprMVar || y.hasExprMVar || h.hasExprMVar then
    throwError "Metavariables in uswap"
  let f := x.getAppFn
  let as := x.getAppArgs
  let bs := y.getAppArgs
  unless as.size == bs.size && (← withReducible (isDefEq f y.getAppFn)) do
    throwError "Not the same predicate: {x}, {y}"
  let diff ← (as.zip bs).zipIdx.filterM fun ((a, b), _) => do
    return !(← withReducible (isDefEq a b))
  if diff.isEmpty then throwError "No differing arguments"
  let ix := diff.map (·.2)
  let xs := diff.map (·.1.1)
  let ys := diff.map (·.1.2)
  let zero := mkNatLit 0
  let t ← localType zero (← xs.mapM inferType) fun args =>
    mkAppN f ((ix.zip args).foldl (fun s (i, v) => s.set! i v) as)
  let l ← mkFreshExprSyntheticOpaqueMVar t
  let u ← tuple xs
  let v ← tuple ys
  let eq ← withIdx fun i => do
    mkLambdaFVars #[i] (← mkEq (u.beta #[i]) (v.beta #[i]))
  let e ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Ev #[eq]) (← g.getTag)
  let pr ← mkAppOptM ``Local.congr #[zero, none, none, l, u, v, e]
  g.assignIfDefEq (← mkAppM ``Iff.mp #[pr, h])
  return (l.mvarId!, e.mvarId!)

/-- `uswap h` transforms a goal `P y`, given `h : P x`, into `Ev (x = y)`,
using `show_local` to prove locality of `P` at level 0. More generally compares
the arguments of two applications (using reducible defeq); they must differ
in a nonempty set of independent family arguments. Leaves the goal
`Ev ((x₁,x₂,...) = (y₁,y₂,...))` for the differing arguments (and possibly
locality subgoals first).

Optional `uswap h using [a, b]` to pass locality hints. For performance,
provide locality lemmas. The goal and proof term should be fully specified
(no placeholders).
-/
scoped syntax &"uswap " term (" using " "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| uswap $h $[using [$hs,*]]?) => withMainContext do
  let h ← instantiateMVars (← elabTerm h none)
  let (l, e) ← swap (← getMainGoal) h
  replaceMainGoal [l, e]
  focus <| evalTactic (← `(tactic| show_local $[[$hs,*]]? <;> try apply Nat.zero_le))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
