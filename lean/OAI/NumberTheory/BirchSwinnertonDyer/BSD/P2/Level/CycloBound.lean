module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.CycloTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.CycloImpl

/-!
# Upper ramification in cyclotomic towers
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level

/-- Upper breaks over p are at most n + O(1) on cyclotomic towers. -/
theorem upper_cycloTower_bound (F : Level) (p : Nat.Primes) :
    ∃ C : ℝ, ∀ (n : ℕ) [Places (F.cycloTower p n)] (w : FPlace (F.cycloTower p n)),
      w.p = p → ∀ r : ℝ, n + C ≤ r → w.upper ℚ r = ⊥ := by
  exact upper_cycloTower_bound' F p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level
