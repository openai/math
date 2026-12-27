module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Repetition preserves lightness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α : Type}

theorem linLe_bump (b : Budget α) : (b.comp Prod.fst).LinLe b.bump := by
  refine ⟨b.le_bump,(Lin.refl _).of_le' ?_⟩
  rintro ⟨i,j⟩
  change |b.u i| ≤ b.bump.u (i,j)
  rw [abs_of_nonneg (b.u_pos i).le,b.bump_u]
  exact le_add_of_nonneg_right (mul_nonneg (scale_pos _).le (Nat.cast_nonneg _))

theorem Light.bump {b : Budget α} (h : b.Light) : b.bump.Light :=
  h.reindex b.le_bump

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget
