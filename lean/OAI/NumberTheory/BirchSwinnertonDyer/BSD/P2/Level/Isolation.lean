module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Isolation.IsolationImpl

/-!
# Isolation of place stabilizers and growth of residue degrees
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level

open Filter

lemma eventually_of_smul {F : Level} {v w : Place F} (h : v ≠ w) :
    ∀ᶠ L in atTop, ∀ (hFL : F ≤ L) (x y : Place L) (g : L.G),
      below hFL x = v → below hFL y = w → g • x = x → g • y = y → restr hFL g = 1 := by
  exact Isolation.eventually_of_smul h

lemma eventually_inertiaDeg_gt (p : Nat.Primes) (n : ℕ) :
    ∀ᶠ L : Level in atTop, ∀ w : FPlace L, w.p = p → n < w.inertiaDeg ℚ := by
  exact Isolation.eventually_inertiaDeg_gt p n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level
