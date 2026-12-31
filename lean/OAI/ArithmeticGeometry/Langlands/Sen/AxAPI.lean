module

public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# Ax approximation statement

See manuscript 07 `lem:axloss`, here in norm form and without
integrality assumptions. We also allow general complete base.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

/-- Ax approximation at loss two. -/
class AxAPI : Prop where
  cp {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (QpBar p))
    {r : ℝ} (hr : 0 < r) {x : Cp p}
    (hx : ∀ g : K.fixingSubgroup, ‖g • x - x‖ ≤ r) :
    ∃ y : K, ‖x - algebraMap K (Cp p) y‖ ≤ p ^ 2 * r
  general (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] {L : Type} [NontriviallyNormedField L]
    [NormedAlgebra K L] [IsAlgClosure K L] {r : ℝ} (hr : 0 < r)
    {x : L} (hx : ∀ g : L ≃ₐ[K] L, ‖g x - x‖ ≤ r) :
    ∃ y : K, ‖x - algebraMap K L y‖ ≤ p ^ 2 * r

end OAI.ArithmeticGeometry.Langlands.Sen
