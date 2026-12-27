module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CrossingDefs
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Collision.Asymptotic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

open Filter

/-- Integral two-cut decomposition with shifted logarithmic rank bounds. -/
theorem eventually_crosses {t u p q : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hp : 0 < p) (hq : 0 < q)
    (h : 2 * (t^2 + u^2) < p^2 + q^2) :
    ∀ᶠ n : ℕ in atTop, Crosses
      (Fin ⌈Real.exp (n*t)⌉₊) (Fin ⌈Real.exp (n*u)⌉₊)
      ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊ := by
  exact Collision.eventually_crosses_core ht hu hp hq h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
