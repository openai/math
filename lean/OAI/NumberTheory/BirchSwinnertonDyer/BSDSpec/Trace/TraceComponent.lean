module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Intersection of all relatively Zariski clopen subsets of `M` containing 1.
Criterion for `x ∈ M`: for every partition of `M` by Zariski closed sets
`A` and `B` with `1 ∈ A`, we have `x ∈ A`. -/
def componentSet (M : Subgroup (GL n ℂ)) : Set (GL n ℂ) :=
  {x | x ∈ M ∧
    ∀ A B, ZClosed A → ZClosed B →
      (M : Set (GL n ℂ)) ⊆ A ∪ B → (∀ y ∈ M, y ∈ A → y ∈ B → False) →
      1 ∈ A → x ∈ A}

/-- Identity component as a subgroup of `GL` (generation does not change the set). -/
def component (M : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  Subgroup.closure (componentSet M)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
