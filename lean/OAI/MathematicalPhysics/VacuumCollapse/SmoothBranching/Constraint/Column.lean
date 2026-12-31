module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ParamAPI

/-!
# Residual columns for supported repair

Some applications in AD require solving the constraints up to a finite-dimensional
error. Modify Zd1.2–3 by including auxiliary *columns* supported in the interior.
We use a whole subspace in the density hypothesis — finite dimensionality is not
important for the parametrix itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

@[expose] public section

open Function Set PDE
open scoped ContDiff Matrix.Norms.Elementwise

/-- A space of smooth auxiliary residuals, supported in the interior. -/
def Columns (D : Set (V 3)) (S : Submodule ℝ Source) : Prop :=
  ∀ g ∈ S, IsPeriodic g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ interior D

/-- As in `Density`, adding columns. -/
def ColumnDensity (T : Pair → Source) (D : Set (V 3)) (S : Submodule ℝ Source) : Prop :=
  ∀ f : Source, IsPeriodic f → ContDiff ℝ ∞ f → tsupport f ⊆ interior D →
    ∀ ε > (0 : ℝ), ∃ z : Pair, IsPeriodic z ∧ ContDiff ℝ ∞ z ∧ IsSymm z ∧ support z ⊆ D ∧
      ∃ g ∈ S, HBall 6 (f - (L z + T z) - g) ε

@[simp] theorem columns_bot (D : Set (V 3)) : Columns D ⊥ := by
  intro g hg
  rw [Submodule.mem_bot] at hg
  rw [hg, tsupport_zero]
  exact ⟨isPeriodic_const _, contDiff_const, empty_subset _⟩

@[simp] theorem columnDensity_bot (T : Pair → Source) (D : Set (V 3)) :
    ColumnDensity T D ⊥ ↔ Density T D := by
  simp only [ColumnDensity, Density, Submodule.mem_bot, exists_eq_left, sub_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
