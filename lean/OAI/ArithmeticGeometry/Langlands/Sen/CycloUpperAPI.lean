module

public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.ArithmeticGeometry.Langlands.Cyclo

/-!
# Cyclotomic character on upper groups of ℚp
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

/-- The cyclotomic image of the upper group is exactly the unit filtration. -/
class CycloUpperAPI : Prop where
  mem (p : ℕ) [Fact p.Prime] (r : ℝ) (x : ℚ_[p]) :
    (∃ g ∈ AbsGal.upper ℚ_[p] r, cycloQ ℚ_[p] p g = x) ↔
      ‖x‖ = 1 ∧ ‖x - 1‖ ≤ ((p : ℝ)^⌈r⌉₊)⁻¹

end OAI.ArithmeticGeometry.Langlands.Sen
