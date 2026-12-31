module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep
public import OAI.NumberTheory.Langlands.OCRealization

import all OAI.NumberTheory.Langlands.Valid
import all OAI.NumberTheory.Langlands.Base.Impl

/-! Characterization of goodness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

variable {B : Base} {D : ℝ → ℕ}

theorem good_iff : B.Good D ↔
    B.Regular ∧ (∃ Λ, B.R.EC Λ) ∧ B.R.SeparatesAbove D ∧ B.Ordinary :=
  Iff.rfl

theorem good (hr : B.Regular) {Λ} (he : B.R.EC Λ)
    (hs : B.R.SeparatesAbove D) (ho : B.Ordinary) :
    B.Good D :=
  good_iff.mpr ⟨hr, ⟨Λ, he⟩, hs, ho⟩

theorem Good.separatesAbove (h : B.Good D) : B.R.SeparatesAbove D :=
  (good_iff.mp h).2.2.1

theorem ordinary (B : Base) [B.Valid] : B.Ordinary := by
  obtain ⟨_, h⟩ := Valid.exists_good (B := B)
  exact (good_iff.mp h).2.2.2

theorem separating (B : Base) [B.Valid] [LengthComplete B.R.N] :
    Separating B.R.N := by
  obtain ⟨_, h⟩ := Valid.exists_good (B := B)
  exact h.separatesAbove.separating

end OAI.NumberTheory.Langlands.Base
