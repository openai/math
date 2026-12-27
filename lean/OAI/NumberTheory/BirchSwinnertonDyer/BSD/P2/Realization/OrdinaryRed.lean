module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JumpOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduce

/-! Compatibility across ordinary coefficient levels -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization
open SharedCat P3

variable (R : Realization) [R.World] (p : Nat.Primes)
  {I : Type} [Finite I] [LinearOrder I] {x : ℝ}

section

variable {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (B : AxBlock ℝ I)
local notation "r" => Atlas.rays I Seam (atlas Pole)

lemma sound_red :
    (R.redTxn h B).Sound r r (R.apply n _) (R.apply m _) :=
  ⟨R.setting n B, R.setting m B, TMap.Rays.id _, R.carries_baseChange h _⟩


lemma pFan_red {i} (hi : B.k i = x) (f : R.pSmall p x) :
    (R.redTxn h B).TowerRel ((R.windowPort p n B i hi).pFan f)
      ((R.windowPort p m B i hi).pFan f) :=
  WindowPort.towerRel _ _ (R.sound_red h B) (fun _ _ => R.fan_red _ h hi) _

end


lemma window_red {m n : ℕ} (h : m ≤ n) (B : AxBlock ℝ I) (i : I) :
    (R.windowActs p n B i).Rel (R.windowActs p m B i)
      (R.redTxn (pow_dvd_pow p.val h) B).TowerRel :=
  (R.broadcast p n B i rfl).towerRel (R.broadcast p m B i rfl)
    (R.sound_red (pow_dvd_pow p.val h) B)
    (fun _ _ => R.fan_red _ _ rfl)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
