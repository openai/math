module
public import OAI.NumberTheory.BSD.RADCOM.ST.QGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Full phase groups
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped Quaternion
open MeasureTheory

namespace OAI.NumberTheory.BSD.RADCOM.QGroup

open scoped RealInnerProductSpace

/-- A phase group with full quaternionic span in the strong finite-sums sense; includes
the Haar covariance and two elementary properties in frequent use. -/
structure Full (G : QGroup) : Prop where
  neg_one_mem : (-1 : ℍ) ∈ G
  integral_coe : (∫ g : G, (g : ℍ) ∂G.haar) = 0
  cov (x : ℍ) : (∫ g : G, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂G.haar) = (4⁻¹ : ℝ) • x
  sum (x : ℍ) : ∃ n : ℕ, 0 < n ∧ ∃ g : Fin n → G, ∑ i, (g i : ℍ) = x

end OAI.NumberTheory.BSD.RADCOM.QGroup
