module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-! # Solar readings at endpoint indicators -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
  [SunAPI] {R : Scope L W} (h : R.Valid)

include h

theorem Valid.J_top (p : R.Room) : R.J (.ind ⊤) p = rk p := by
  have e : Score2.ind (⊤ : L) = (0 : Score2 L).addConst 1 := by
    ext t
    simp only [Score2.toScore_ind, Score2.toScore_addConst, Score2.toScore_zero, Score.ge_ind,
      Score.ge_addConst, Score.zero_def, Score.ge_constant, sub_nonpos]
    split_ifs <;> first | rfl | linarith
  rw [e, h.sf.J_add, h.sf.J_zero_left]
  ring

theorem Valid.J_bot (p : R.Room) : R.J (.ind ⊥) p = 0 := by
  have e : Score2.ind (⊥ : L) = 0 := by
    ext t
    simp [Score.ge_constant, Score.zero_def]
  rw [e, h.sf.J_zero_left]

end OAI.NumberTheory.Langlands.BlochKato.Section.Scope
