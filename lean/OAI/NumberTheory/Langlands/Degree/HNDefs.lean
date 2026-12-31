module

public import OAI.NumberTheory.Langlands.RankedDegree
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Slope filtration (definitions)

See Paper 1, "Slopes and changes of degree".
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- The upper levels optimize the net objective. -/
def IsHN (D : Degree L) (F : Score L) : Prop :=
  ∀ t, D.net t (F.ge t) = D.profit t

open scoped Classical in
/-- The slope filtration; the fallback is irrelevant assuming `CutOK`. -/
def hn (D : Degree L) : Score L :=
  if h : ∃ F, D.IsHN F then h.choose else 0

theorem isHN_of_exists {D : Degree L} (h : ∃ F, D.IsHN F) : D.IsHN D.hn := by
  rw [hn, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.Degree
