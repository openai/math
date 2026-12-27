module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LiftDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Template
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Diagonal

/-!
# Modular API for dimension induction

For the midpoint extension see `ClassTF.modular_midpoint`.
No epsilonization in the lifting criterion's cheap comparison:
one can always put the epsilon into the (enlarged) source beforehand.

This corresponds to AR's wire templates and diagonal lifting.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

open Filter

variable {P J K : Type} [Finite P] [Nonempty P]

theorem exists_modular_bool :
    ∃ F : TF Bool ℚ, F.Modular ∧ F.dist true false = 1 := by
  exact Lift.seed

/-- AR wire templates, generalized to an arbitrary finite menu of
nonzero integral tensors, arbitrary integral target.
Here `M` is any sufficiently large margin bound determined by the
tensors alone; then we may choose any exponential rate `r>1` and
low/high accuracy budgets `lo,hi`. -/
theorem Lift.templates [Finite J] [Nonempty J]
    {t : Ten P ℚ} {x : J → Ten P ℚ}
    (ht : t.Integral) (hx : ∀ j, (x j).Integral) (hn : ∀ j, (x j).NZ)
    (h : ∀ F : TF P ℚ, F.Modular → F.Normalized → ∃ j, F t ≤ F (x j)) :
    ∀ᶠ M : ℕ in atTop, ∀ r : ℝ, 1 < r → ∀ lo hi : ℕ,
      ∀ᶠ m in atTop, Nonempty (Lift.Template t x M lo hi m r) := by
  exact Lift.templatesCore ht hx hn h

/-- Diagonal lifting. -/
theorem Ten.supplies_of_liftable [Field K] [NumberField K]
    {x t : Ten P K} (hx : x.Integral) (hn : x.NZ) (ht : t.Integral)
    (h : Lift.Liftable x t) : x.Supplies t := by
  exact Lift.diagonal hx hn ht h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
