module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BResImpl

/-!
# Weil restriction compatibility of the arithmetic constant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

variable (K : Type) [Field K] [NumberField K]
  {L : Type} [Field L] [NumberField L] [Algebra K L] (A : AV L)

theorem rank_res : (A.res K).rank = A.rank := rank_congr _ _ (A.resPts K)
theorem torsCount_res : (A.res K).torsCount = A.torsCount := torsCount_congr _ _ (A.resPts K)

variable [Places K] [Places L]

private theorem height_iso :
    ∃ e : (A.res K).dual.pts K ≃+ A.dual.pts L, ∀ x y,
      (A.res K).height (algebraMap K K) x y =
        A.height (algebraMap L L) (A.resPts K x) (e y) := by
  exact BResImpl.height_iso K A

theorem torsCount_dual_res :
    (A.res K).dual.torsCount = A.dual.torsCount :=
  torsCount_congr _ _ (height_iso K A).choose

theorem regulator_res : (A.res K).regulator = A.regulator := by
  obtain ⟨e,he⟩ := height_iso K A
  have hP := (A.res K).isMWBasis_mwP
  have hQ := (A.res K).isMWBasis_mwQ
  rw [regulator_eq _ hP hQ, regulator_eq _ (hP.map (A.resPts K)) (hQ.map e)]
  simp_rw [he]
  rfl


private theorem other_rat (A : AV L) :
    (A.res ℚ).period = A.period ∧
      (∏ᶠ v, (A.res ℚ).tamagawa v) = (∏ᶠ w, A.tamagawa w)
      ∧ Nat.card (A.res ℚ).Sha = Nat.card A.Sha := by
  exact BResImpl.other_rat A

theorem B_res (A : AV L) : (A.res ℚ).B = A.B := by
  obtain ⟨hper,htam,hsha⟩ := other_rat A
  rw [B, B, hper, htam, hsha, regulator_res, torsCount_res, torsCount_dual_res]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
