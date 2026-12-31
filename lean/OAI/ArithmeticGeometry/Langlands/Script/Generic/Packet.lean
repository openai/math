module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPAPI
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Based

/-!
# A homogeneous master family
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable {C : Ac.{0}} [Scalar C] [Abel C] [Measured C] {Y : C}
variable {I T : Type} [Fintype I]

/-- Homogeneous family of solutions, with positive coordinate projections
at one chosen displacement. -/
structure Packet (A : Demand d Y I T) (l : Ultrafilter (Param d)) where
  m : ℕ
  pos : 0 < m
  O : C
  p : Param d → Mor O (Vec I Y)
  based : Based (gamma (ss d m)) p
  sol (c : Param d) : (p c).range ≤ A.sol c
  c₀ : Param d
  ρ : ℝ
  positive : 0 < ρ
  high (i : I) : A.Live l i → ρ ≤ (len C).rk (p c₀ ≫ₐ proj Y i)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
