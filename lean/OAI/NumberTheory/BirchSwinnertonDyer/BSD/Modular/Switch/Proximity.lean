module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Brief.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Big
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Near.ProximityImpl

/-!
# Torsion is locally constant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.Modular.Switch

theorem proximity (E : Brief ℚ) (q : Nat.Primes) (n : ℕ) (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : Brief ℚ, ‖(E.a : ℚ_[q]) - D.a‖ < ε → ‖(E.b : ℚ_[q]) - D.b‖ < ε →
    ∃ f : Tor E.ec n ≃+ Tor D.ec n, ∀ (g : Gq q) x y,
      y.val = loc q g • x.val → (f y).val = loc q g • (f x).val := by
  exact Near.proximity E q n hn

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
