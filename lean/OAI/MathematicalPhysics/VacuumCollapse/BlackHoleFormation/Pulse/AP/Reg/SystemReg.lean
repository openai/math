module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-! # The `ap_reg` tactic

An extensible version of `smooth_at` via the matching engine of
`tangent_deriv`. See the tactic docstring.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Reg

set_option autoImplicit false
public section

open scoped ContDiff

-- Grade weakening, in the format expected by TangentTactic.

theorem lowerCD {k : Type*} [NontriviallyNormedField k]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace k E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace k F]
    {m : ℕ∞ω} {f : E → F} {x : E} {n : ℕ∞ω}
    (h : ContDiffAt k n f x) (hmn : m ≤ n) :
    ContDiffAt k m f x := h.of_le hmn

meta section
open SmoothBranching
open Lean SmoothBranching.TangentTactic

initialize registry : SimpleScopedEnvExtension Name (List Name) ←
  registerSimpleScopedEnvExtension {
    initial := []
    addEntry := fun ns n => n :: ns
  }

scoped syntax (name := ap_reg) &"ap_reg" (ppSpace (prio <|> ident))? : attr
attribute [macro ap_reg] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``ap_reg
  descr := "rule for ap_reg; conclusion ContDiffAt"
  add n _ kind := do
    ensureAttrDeclIsPublic ``ap_reg n kind
    unless (← getConstInfo n).type.getForallBody.isAppOf ``ContDiffAt do
      throwError "expected ContDiffAt rule"
    registry.add n kind
}

private def engine (names : List Name) : Engine where
  builtin := names
  judgments := [{
    name := ``ContDiffAt
    focus := 9
    rigid := 1
    constRule? := some ``contDiffAt_const
    idRule? := some ``contDiffAt_id
    comp := [``ContDiffAt.comp]
    array? := some {
      codomain := 5
      pi := ``SmoothAt.vector_intro
      eval := ``SmoothAt.vector_eval
      matrix := ``SmoothAt.matrix_intro
      matrixEval := ``SmoothAt.matrix_eval
    }
    weaken? := some ⟨8, ``lowerCD⟩
  }]

open Elab Tactic

/--
Applies rules recursively to `ContDiffAt ℝ` goals.

* Use directly `ap_reg` or provide additional rule names: `ap_reg [h₁, ...]`.
  Optional `only` before the list excludes automatic local hypotheses.
* Rules (in order, no backtracking): syntactic constants and identity;
  additional rules; locals (newest first); `@[ap_reg]` rules (newest first).
  Fallbacks: lambda construction of arrays, projection, last-argument composition.
* Rules should have `ContDiffAt` conclusion. Matches syntactic head
  and arity of `f x`, after head beta/let,
  saturated id and composition; inner terms unified mostly at instances
  transparency (or `ap_reg semireducible` for stronger but slower
  unification). No general unfolding. Avoid metavariables.
* Returns unsolved premises, abstracting used binders. May leave order
  goals `n ≤ m` (even if false: prioritize the right rule by supplying
  it explicitly). Expected to determine all data when matching each
  rule, leaving only independent proof premises.
-/
scoped syntax &"ap_reg" (&" semireducible")? (&" only")? (" [" ident,* "]")? : tactic

elab_rules : tactic
| `(tactic| ap_reg $[semireducible%$semi]? $[only%$only]? $[[$extra,*]]?) => do
  let ids := if let some extra := extra then extra.getElems else #[]
  evalSatisfy (engine (registry.getState (← getEnv))) ids semi.isSome only.isNone

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Reg
