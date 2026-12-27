module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Field
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.BoundImpl.BoundImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSplit

/-!
# Bounded denominators
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F

open scoped LaurentSeries

/-- A congruence modular function, holomorphic on the upper half-plane,
with algebraic q-expansion, has bounded denominators. -/
theorem Hol.denominator {f : F} (h : f.Hol)
    {d : ℕ} {s : ℂ⸨X⸩} (hs : f.mer.HasQ d s)
    (ha : ∀ i, IsAlgebraic ℚ (s.coeff i)) :
    ∃ c : ℕ, 0 < c ∧ ∀ i, IsIntegral ℤ (c * s.coeff i) := by
  exact Geo.BoundImpl.denominator h hs ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F
