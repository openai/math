module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Side
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.ExamTower

/-!
# Exam ink with a BKF wing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {K : Kit p I} (W : K.Wing)

def ink (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) : CMP.Ink p I K.Pos where
  ρ := ρ
  lens g h := W.cocycle (Local.speaker p h)⁻¹ - W.cocycle (Local.speaker p g)⁻¹

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing
