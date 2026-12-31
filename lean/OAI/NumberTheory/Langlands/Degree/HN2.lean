module

public import OAI.NumberTheory.Langlands.Degree.DegreeEnergy
public import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Slope score in L²
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

open Classical in
/-- Slope score, defaulting to zero outside finite energy case. -/
def hn2 : Score2 L :=
  if h : D.hn.L2 then ⟨D.hn, h⟩ else ⟨0, Score.bounded_zero.l2⟩

theorem hn2_eq (h : D.hn.L2) : D.hn2.toScore = D.hn := by
  rw [hn2, dite_eq_left h]

end Degree

end OAI.NumberTheory.Langlands
