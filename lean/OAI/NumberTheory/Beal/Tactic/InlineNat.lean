module
public meta import Lean.Elab.Tactic.ElabTerm

/-!
A term elaborator `inline_nat`, for in-kernel computation of simple checker circuits
on Nat (Lean's built-in primitive natural-number reductions). The intent is to
inline all definitions, beta- and zeta-reduce, and project from known tuples,
leaving applications of primitives such as `Nat.add` directly rather than through
typeclasses. It is expected that the corresponding optimized definition will be
proved *definitionally equal* to the original checker. This elaborator is not
trusted, of course: you still have to prove the equality.

Example usage:

    def slow (x : Nat) : Nat := (x+1)*(x+1)
    noncomputable def fast : Nat → Nat := inline_nat [] slow
    theorem correct : fast = slow := by inline_nat_rfl

`inline_nat [c₁, …]` adds constants at which to stop inlining (e.g. to modularize a
large checker). Use on a bare name or closed function if possible. `noncomputable`
is to avoid trying to compile a potentially very deeply nested expression.

Notes:
* This targets straight-line programs, possibly composed with tuples, simple Nat
  folds and branches. Avoid e.g. general recursion, pattern matching and decidability.
  Tends to work better with direct projections, `bif`, `Nat.ble` and `==`.
* The definitional equality proof intentionally does not happen here. It can
  exhibit inadvertent reduction under free variables as usual. If problematic,
  try abstracting large constants as parameters in the input checker. More
  robust but intrusive: make all circuit primitives themselves fields of
  an input record (optimize on the constructor form so projections reduce).
* Mind exponential DAG blowup. Check the inlined definition on small
  examples only!
-/

namespace OAI.NumberTheory.Beal.Tactic.InlineNat

open Lean Elab Term

private meta def boundaries : Array Name := #[
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.div, ``Nat.mod, ``Nat.beq, ``Nat.ble,
  ``Nat.gcd, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.land, ``Nat.lor, ``Nat.xor,
  ``cond, ``Bool.and, ``Bool.or, ``Bool.not, ``ite, ``dite
]

private meta abbrev M := StateT (Std.HashMap Expr Expr) CoreM

private meta def visit (stop : Array Name) : Nat → Expr → M Expr
  | 0, _ => throwError "inline_nat recursion limit"
  | fuel+1, e => do
    if let some r := (← get)[e]? then return r
    let go := visit stop fuel
    let args := e.getAppArgs
    let r ← match e.getAppFn with
    | .lam n ty body bi =>
      if args.isEmpty then
        pure (.lam n (← go ty) (← go body) bi)
      else
        go e.headBeta
    | .forallE n ty body bi =>
      pure (.forallE n (← go ty) (← go body) bi)
    | .letE _ _ v body _ => go (mkAppN (body.instantiate1 v) args)
    | .mdata _ b => go (mkAppN b args)
    | .const c us =>
      if let .defnInfo v := ← getConstInfo c then
        if stop.contains c then
          pure (mkAppN e.getAppFn (← args.mapM go))
        else
          go (mkAppN (v.value.instantiateLevelParams v.levelParams us) args)
      else
        pure (mkAppN e.getAppFn (← args.mapM go))
    | .proj typeName i b =>
      let b ← go b
      let field? ← do
        let some c := b.getAppFn.constName? | pure none
        let .ctorInfo v ← getConstInfo c | pure none
        pure b.getAppArgs[v.numParams + i]?
      if let some field := field? then
        if args.isEmpty then pure field
        else go (mkAppN field args)
      else pure (mkAppN (.proj typeName i b) (← args.mapM go))
    | f => pure (mkAppN f (← args.mapM go))
    modify (·.insert e r)
    return r

public meta section

/-- Inline the given checker term down to `Nat` primitives. The list
`[f, g, ...]` stops inlining at the indicated constants. See file header. -/
elab "inline_nat " "[" cs:ident,* "] " e:term : term <= ty => do
  let mut stop := boundaries
  for c in cs.getElems do
    stop := stop.push (← realizeGlobalConstNoOverloadWithInfo c)
  let v ← elabTermAndSynthesize e (some ty)
  let v ← instantiateMVars v
  let (r, _) ← (visit stop (← MonadRecDepth.getMaxRecDepth) v).run {}
  return r

open Elab Tactic in
/-- Close an equality goal directly with reflexivity, leaving the conversion
to the kernel. Useful when its definitional equality algorithm does well but
the elaborator's doesn't. On conversion failure this gives a kernel error. -/
elab "inline_nat_rfl" : tactic => withMainContext do
  let some (_, lhs, _) := (← getMainTarget).eq? | throwError "expected equality"
  (← getMainGoal).assign (← Meta.mkEqRefl lhs)
  replaceMainGoal []

end

end OAI.NumberTheory.Beal.Tactic.InlineNat
