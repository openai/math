module

public import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The summation kernel condition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Preadditive C]
    {X Y : C} {I : Type*} [Fintype I]

/-- The family of arrows sums to zero and has joint image the whole
kernel of summation, expressed by testing families of maps out.

Indeed, maps killing that joint image will factor through summation.
We require the components to agree (we need no nonempty-index
assumption). In an abelian category this gives the image assertion
by testing on the cokernel of the map with components `f i`. -/
def HoldsBalance (f : I → (X ⟶ Y)) : Prop :=
  ∑ i, f i = 0 ∧
    ∀ ⦃T : C⦄ (g : I → (Y ⟶ T)), (∑ i, f i ≫ g i) = 0 → ∀ i j, g i = g j

theorem HoldsBalance.epi [Nontrivial I] {f : I → (X ⟶ Y)}
    (h : HoldsBalance f) (i : I) : Epi (f i) := by
  classical
  constructor
  intro T g k e
  obtain ⟨j, hj⟩ := exists_ne i
  have eq := h.2 (fun j => if j = i then g - k else 0) (by
    apply Finset.sum_eq_zero
    intro m _
    split
    · subst m; simp [e]
    · simp) i j
  simpa [hj, sub_eq_zero] using eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
