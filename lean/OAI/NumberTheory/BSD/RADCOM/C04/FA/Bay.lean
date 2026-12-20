module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Data
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.SectorData

/-!
# The second-side ambient

Used in assembly, normally with an arithmetic system receiving it, and
a first-side diagram paired to it for transfer.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open OAI.NumberTheory.BSD.RADCOM.C04.Lift OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

structure Bay where
  L : Type 1
  [rank : RankLat L]
  cost : L → ℝ≥0∞
  good : GoodCost cost
  δ : SectorData L

namespace Bay
attribute [instance] rank

variable (B : Bay)

/-- Above a base cut with finite cost. -/
structure Over (b x : B.L) : Prop where
  le : b ≤ x
  fin : B.cost x ≠ ⊤

/-- Cost, used when finite. -/
def fee (x : B.L) : ℝ := (B.cost x).toReal

lemma fee_nonneg (x : B.L) : 0 ≤ B.fee x := ENNReal.toReal_nonneg

end Bay
end OAI.NumberTheory.BSD.RADCOM.C04.FA
