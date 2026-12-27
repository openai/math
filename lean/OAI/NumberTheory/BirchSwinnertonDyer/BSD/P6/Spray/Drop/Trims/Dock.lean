module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Pennon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Harbor

/-!
# The Laurent restriction formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}
open Plate Vista
variable {Φ : Sea p ≃+* ℂ} {Y : QP ℚ} {x : qq.pt Y}

/-- Restrict to the Laurent point. -/
theorem Trims.predicts {z : ∀ n : ℕ, GalAbs ℚ → Y.B qq.emb (ZMod (p.val ^ n))}
    {w : Rift p} (h : Trims Φ x z w) (hΦ : Aligned Φ) {H : Gp p → Rift p}
    (hH : ∀ (g : Gp p) (n : ℕ), Whispers Φ x (z n ((ratPlace p).loc g)) (H g)) :
    Predicts H w := by
  exact trims_predicts h hΦ hH

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
