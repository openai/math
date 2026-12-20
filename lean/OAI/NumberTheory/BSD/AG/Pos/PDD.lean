module
public import OAI.NumberTheory.BSD.AG.Widths.Basic

/-!
# PDD increments

These encode semipositive increments with strict positivity required
only on divided axes. For widths in `GoodWidthIn`, with no cross terms
between ordinary and divided axes, we use the equivalent working notion
of dominating a small rational multiple of the identity on the divided
part of the scope.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open scoped ComplexOrder

def divPart (J : Scope) : Scope :=
  J.filter fun i => i.div = true

@[simp] theorem mem_divPart {i : Axis} {J : Scope} :
    i ∈ divPart J ↔ i ∈ J ∧ i.div = true := Finset.mem_filter

theorem divPart_subset (J : Scope) : divPart J ⊆ J :=
  fun _ h => (mem_divPart.mp h).1

theorem allDiv_divPart (J : Scope) : AllDiv (divPart J) :=
  fun _ h => (mem_divPart.mp h).2

theorem AllDiv.divPart_eq {J : Scope} (h : AllDiv J) :
    divPart J = J := Finset.filter_true_of_mem h

/-- Dominates a small identity on the divided block in Loewner order. -/
def PDD (J : Scope) (W : Width) : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ε • projW (divPart J) ≤ W

theorem PDD.mono {J : Scope} {U V : Width}
    (h : PDD J U) (hUV : U ≤ V) : PDD J V :=
  let ⟨ε, hε, le⟩ := h
  ⟨ε, hε, le.trans hUV⟩

end OAI.NumberTheory.BSD
