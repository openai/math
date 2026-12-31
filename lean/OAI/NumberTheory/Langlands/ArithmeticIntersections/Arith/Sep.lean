module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.SeparatingFlags

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Separating with explicit thresholds. -/
def SeparatesAbove (R : Arith) (D : ℝ → ℕ) : Prop :=
  ∃ _ : LengthComplete R.N, ∀ ε > 0, ∀ n ≥ D ε, SepAt R.N n ε

variable {R : Arith} {D : ℝ → ℕ}

theorem SeparatesAbove.complete (h : R.SeparatesAbove D) : LengthComplete R.N :=
  h.choose

variable [LengthComplete R.N]

theorem separatesAbove_iff :
    R.SeparatesAbove D ↔ ∀ ε > 0, ∀ n ≥ D ε, SepAt R.N n ε :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨inferInstance,h⟩⟩

theorem SeparatesAbove.separating (h : R.SeparatesAbove D) : Separating R.N :=
  fun ε hε => Filter.eventually_atTop.mpr ⟨D ε, separatesAbove_iff.mp h ε hε⟩

theorem exists_separatesAbove (h : Separating R.N) : ∃ D, R.SeparatesAbove D := by
  classical
  let D ε := Classical.epsilon fun d => ∀ n ≥ d, SepAt R.N n ε
  exact ⟨D, separatesAbove_iff.mpr fun ε hε =>
    Classical.epsilon_spec (Filter.eventually_atTop.mp (h ε hε))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
