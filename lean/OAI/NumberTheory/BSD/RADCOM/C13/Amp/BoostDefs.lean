module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDefs

/-!
# Width certificate for the lifting argument
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

variable {d : ℕ} (M : Marks d)

def kick (i : Fin d) (c e : ℚ) : HMat ℕ :=
  c • (QMat.unitRow M.vl).sq - e • (QMat.unitRow (M.vr i)).sq

/-- The width diagram can gain arbitrarily much. -/
def Boost (ta tw : ℚ) (ν : ℝ) (a w : Fin d → ℚ) (y z : HMat ℕ) : Prop :=
  ∃ b w', (∀ i, ta < b i) ∧ (∀ i, tw < w' i) ∧
    ∀ K : ℝ, ∃ (i : Fin d) (c e : ℚ) (t t' : Fin d → ℚ) (J P : HMat ℕ),
      0 ≤ c ∧ 0 ≤ e ∧ K ≤ c * ν - e ∧
      J.Step ∧ J.On M.all ∧ P.Step ∧ P.On M.free ∧
      (∃ p : ℝ, 2 < p ∧ p • J ≤ z + P) ∧
      kick M i c e + (M.center a w t + J) = M.center b w' t' + y + y

end OAI.NumberTheory.BSD.RADCOM.C13.Amp
