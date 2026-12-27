module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open CategoryTheory Module Common P4
open scoped _root_.Matrix ComplexConjugate

/-- This is L_G⁰ where G has abelian quotient A, using dlog. -/
abbrev Desk {K : Type} [Field K] (A : AV K) : Type := Dual K A.dual.Lie

variable (G : GS ℚ) [G.IsSplitSemiAV] (p : Nat.Primes)

/-- Finite period projection. -/
def pitch : G.primary.dR p →ₗ[ℚ_[p]] G.LieOver ℚ_[p] :=
  (G.cofLieChart p).toLinearMap.comp (G.primary.tan p)

lemma pitch_surj : Function.Surjective (pitch G p) :=
  (G.cofLieChart p).surjective.comp (G.primary.tan_surjective p)

lemma pitch_zero (x) : pitch G p x = 0 ↔ x ∈ G.primary.fil p := by
  rw [pitch, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  exact Hodge.Tangent.mk_eq_zero ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
