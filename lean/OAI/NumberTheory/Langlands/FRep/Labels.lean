module

public import OAI.NumberTheory.Langlands.FRep
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Label definition
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {G E : Type}
variable [Group G] [Field E] [Algebra ℚ_[p] E] (X : FRep E G) (i : G →* Gp p)
variable (τ : fixedBase i →ₐ[ℚ_[p]] E)

/-- Filtered space dimension at a label. -/
def dimDdRFil (j : ℤ) : ℕ :=
  Module.finrank E ↥(X.DdRFiber i τ ⊓ X.DdRFil i j)

/-- Hodge-Tate labels at `τ`: jumps of the de Rham filtration,
with filtration degree `j` giving label `-j` (so cyclotomic has label `+1`).
Used for finite local fields when `X` is de Rham. -/
def htLabels : Multiset ℤ :=
  ∑ᶠ n : ℤ, Multiset.replicate (X.dimDdRFil i τ (-n) - X.dimDdRFil i τ (-n + 1)) n

end OAI.NumberTheory.Langlands.FRep
