module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Bay
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Diagram

/-!
# Incoming diagram

One triple instance of the joint transfer hypotheses.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Lift
open scoped ENNReal

variable [FlagTheory.{1}] {E : Curve}

/-- There is a first-side valid diagram paired into this second ambient,
with cost and local transfer. -/
def Bay.Incoming (B : Bay) (p : Triple) (T : Tariff E) : Prop :=
  ∃ (L : Type 1) (_ : RankLat L) (h : L → ℝ≥0∞) (δ : Delta L) (p' : Pairing L B.L),
    p'.TransfersCost h B.cost ∧
    (∀ q F s, p'.TransfersLocal h (δ q F s) (B.δ q F s)) ∧
    ∃ (D : Diagram E L) (Z : OAI.NumberTheory.ShaFiniteness.F L → Prop),
      D.Valid p h δ Z T ∧ (∀ f, Z f → ∃ f', p'.Rel f f')

end OAI.NumberTheory.BSD.RADCOM.C04.FA
