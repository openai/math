module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.TensorPerm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Perm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonWeilTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Coind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Bridge

/-!
# Permutation twists are base changes

Compare the Euler factors of the twist with those of the restriction of
scalars from the fixed field, via the Tate module: both representations
are coinductions. Thus by Euler compatibility for restriction of scalars
we can rewrite the global product; likewise its logarithm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common _root_.Representation Representation
open scoped RepNotation

variable {K F : Type} [Field K] [NumberField K] [Places K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (i : F →ₐ[K] AlgebraicClosure K)

open IntermediateField GalAbs

section

variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

private def fromCoind {E : Type} [Field E] [NumberField E] [Algebra K E]
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure E) :
    coind (restrict j).toMonoidHom ((A.ρVC ℓ).pull (restrict j).toMonoidHom) ≃ᵣ
      ((A.bc (algebraMap K E)).res K).ρVC ℓ :=
  ((A.resVpC ℓ j).coindEquiv _).trans ((A.bc (algebraMap K E)).resCoindVpC ℓ j).symm

omit [Places K] in
lemma equiv_perm (H : Subgroup Gal(F/K)) :
    Nonempty (((A.ρVC ℓ).tprod (inflate i (.of (perm ℂ H)))) ≃ᵣ
      ((A.bc (algebraMap K (fixedField H))).res K).ρVC ℓ) := by
  obtain ⟨j, hj⟩ := exists_restrict i H
  exact ⟨((A.ρVC ℓ).tprodPerm H (quotient i).toMonoidHom
    (restrict j).toMonoidHom (quotient_surjective i) hj).trans (fromCoind A ℓ j)⟩

omit [Places K] in
lemma equiv_regular :
    Nonempty (((A.ρVC ℓ).tprod (inflate i (.of (leftRegular ℂ _)))) ≃ᵣ
      ((A.bc (algebraMap K F)).res K).ρVC ℓ) := by
  obtain ⟨j, hj⟩ := exists_restrict_aux i ⊥ (AlgHom.id K F) (by
    intro σ
    simp only [Subgroup.mem_bot, AlgHom.coe_id, id_eq]
    exact ⟨by rintro rfl x; rfl, fun h => by ext; apply h⟩)
  refine ⟨(TensorPerm.equiv _ (quotient i).toMonoidHom
    (restrict j).toMonoidHom (1 : Gal(F/K)) ?_ ?_).trans (fromCoind A ℓ j)⟩
  · intro g
    change g ∈ (restrict j).range ↔ (quotient i) g * 1 = 1
    rw [hj]; simp
  · intro y
    obtain ⟨g, hg⟩ := quotient_surjective i y⁻¹
    refine ⟨g, ?_⟩
    change ((quotient i) g)⁻¹ * 1 = y
    rw [hg, inv_inv, mul_one]

end

lemma perm_res (H : Subgroup Gal(F/K)) :
    T A i (.of (perm ℂ H)) =
      ((A.bc (algebraMap K (fixedField H))).res K).euler := by
  funext v
  let := padicComplex (auxPrime v)
  obtain ⟨e⟩ := equiv_perm A i (auxPrime v) H
  rw [factor]
  exact frobPoly_equiv true e v

variable (H : Subgroup Gal(F/K)) [Places (fixedField H)] {z : ℂ}

lemma perm_L (hz : 1/2 < z.re) :
    (T A i (.of (perm ℂ H))).L z =
      (A.bc (algebraMap K (fixedField H))).euler.L z := by
  rw [perm_res]
  have hz' : 3/2 < (z+1).re := by simp; linarith
  simpa only [AV.L, add_sub_cancel_right]
    using (A.bc (algebraMap K (fixedField H))).res_L K hz'

lemma perm_logL (hz : 1/2 < z.re) :
    (T A i (.of (perm ℂ H))).logL z =
      (A.bc (algebraMap K (fixedField H))).euler.logL z :=
  logL_congr (good ..) (AV.eulerCompatible _).good
    (fun _ hw => perm_L A i H (by linarith)) (show _ < z.re by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
