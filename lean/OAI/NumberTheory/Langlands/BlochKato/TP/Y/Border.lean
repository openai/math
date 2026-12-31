module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Permit
import Mathlib.Tactic.LinearCombination

/-!
# Wall-defect length for global interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Slot
open scoped ENNReal

variable {X : Type} [AddCommGroup X] {E : Point} [Module E.R X]
variable {ι Δ : Type} [Fintype ι] {r : Slot.Rim} {ρ : Rate}
  {W Z : Submodule E.R X} {K : ι → Submodule E.R X} {wall : Δ → ℝ → AddSubgroup X}

/-- Surplus length in fitting branch prescriptions with detection on the
seam. The joint-length contribution cancels the area term; only the
mixed-height charge `q` remains. -/
theorem border
    (len : Global E.dime W.toAddSubgroup Z.toAddSubgroup wall r ρ)
    (ok : Permit r (Fintype.card ι) ρ.τ 0 1 1)
    (η : ι → Δ)
    (ker : ∀ i, (K i).toAddSubgroup = Z.toAddSubgroup ⊔ wall (η i) 1)
    (fin : E.length W ≠ ∞) (zw : Z ≤ W) (kw : ∀ i, K i ≤ W)
    (detect : (⨅ i, K i) ≤ Z) :
    (∑ i, E.drop W (K i)) - E.drop W (⨅ i, K i) ≤
      Fintype.card ι * r.f * ρ.q false := by
  have ad : r.Admits ρ.τ 1 := by simpa [Slot.Rim.after] using ok.single
  have one i : E.drop W (K i) = ρ.loss r 1 := by
    rw [drop_eq fin (kw i)]
    unfold Point.coin
    rw [ker, len.individual _ _ zero_le_one ad]

  refine (sub_le_sub_left (E.drop_mono fin le_rfl detect) _).trans (le_of_eq ?_)
  simp_rw [one]
  rw [drop_eq fin zw, len.full,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Rate.loss,Rate.full,Slot.Rim.loss,Slot.Rim.full,ok.spare]
  linear_combination r.f * ρ.area r.x r.y * ok.norm

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
