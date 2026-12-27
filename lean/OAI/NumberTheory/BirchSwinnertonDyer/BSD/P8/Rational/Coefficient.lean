module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.LieDegree


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open BSD.Common _root_.Representation Representation
open scoped RepNotation

variable {K F : Type} [Field K] [NumberField K] [Places K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (i : F →ₐ[K] AlgebraicClosure K)

open IntermediateField P4

variable [Fintype (Subgroup Gal(F/K))] [∀ H : Subgroup Gal(F/K), Places (fixedField H)]

local notation "Ω" => AlgebraicClosure ℚ

private lemma δ_abs (B : Basin) (X : AV Ω) : B.δ X = 0 :=
  B.δ_zero (fun _ => by rw [Basin.degree, B.lambda_zero, map_zero]) X

theorem coefficient (U V : FiniteRep ℂ Gal(F/K))
    (h : ∀ g, ∃ q : ℚ, U.character g - V.character g = q) :
    (∃ b, Expansion (U.character - V.character) b) ∧
    ∀ b, Expansion (U.character - V.character) b →
      0 < artinValue A b ∧
      HasLead ((T A i U).L / (T A i V).L)
        ((A.twistMultiplicity 1 U.ρ : ℤ) - A.twistMultiplicity 1 V.ρ)
        (artinValue A b) := by
  refine ⟨exists_expansion U V h, fun b hb => ⟨artinValue_pos A b, ?_⟩⟩
  let j := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom
  simpa [δ_abs] using leading_rel A i Basin.chosen j hb

theorem coefficient_actual (U : FiniteRep ℂ Gal(F/K))
    (h : ∀ g, ∃ q : ℚ, U.character g = q) :
    (∃ b, Expansion U.character b) ∧
    ∀ b, Expansion U.character b →
      0 < artinValue A b ∧
      HasLead (T A i U).L (A.twistMultiplicity 1 U.ρ) (artinValue A b) := by
  refine ⟨exists_expansion_actual U h, fun b hb => ⟨artinValue_pos A b, ?_⟩⟩
  let j := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom
  simpa [δ_abs] using leading_rel_actual A i Basin.chosen j hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
