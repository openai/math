module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen


set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Common P4

local notation "Ω" => AlgebraicClosure ℚ

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma δ_ec (B : Basin) (E : EC ℚ) (i : ℚ →+* Ω) :
    B.δ (E.toAV.bc i) = 0 := by
  rw [B.δ_bc_rat]
  exact P5.degree_ec B E

/-- Elliptic over ℚ after any base change to a number field. -/
lemma leading_ec (E : EC ℚ) (K : Type) [Field K] [NumberField K] [Places K] :
    let A := E.toAV.bc (algebraMap ℚ K)
    HasLead A.euler.L A.rank A.B := by
  let i : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  exact (leading_iff Basin.chosen _ i.toRingHom).mpr
    (δ_ec _ E (i.toRingHom.comp (algebraMap ℚ K)))

/-- Geometrically isogenous to a product of elliptic curves from ℚ. -/
theorem leading_geo_ec (A : AV K) (i : K →+* Ω)
    {ι : Type} [Fintype ι] (E : ι → EC ℚ)
    (h : (A.bc i).toGS.Isogenous
      (AV.pi (fun a => (E a).toAV.bc (algebraMap ℚ Ω))).toGS) :
    HasLead A.euler.L A.rank A.B := by
  rw [leading_iff Basin.chosen A i,
    Basin.chosen.δ_eq_of_isogenous h, Basin.chosen.δ_pi]
  exact Finset.sum_eq_zero (fun _ _ => δ_ec ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
