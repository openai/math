module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.CoindCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

/-!
# Inflation with change of field
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation

namespace BSD.Common

variable (K : Type) [Field K] [NumberField K]
  {F : Type} [Field F] [NumberField F] [Algebra K F]
  {L : Type} [Field L] [NumberField L] [Algebra F L] [Algebra K L]
  [IsScalarTower K F L]

namespace FiniteRep

abbrev galCoind (U : FiniteRep ℂ Gal(L/F)) : FiniteRep ℂ Gal(L/K) :=
  of (Representation.coind (AlgEquiv.restrictScalarsHom K) U.ρ)

omit [NumberField F] in
lemma character_galCoind (U : FiniteRep ℂ Gal(L/F)) :
    (U.galCoind K).character =
      Representation.induceCharacter (AlgEquiv.restrictScalarsHom K) U.character :=
  Representation.character_coind _ _ (AlgEquiv.restrictScalars_injective K)

variable [IsGalois K L] [IsGalois F L]

lemma character_artin_galCoind (U : FiniteRep ℂ Gal(L/F)) :
    (U.galCoind K).artin.character = (U.artin.coind K).character := by
  let i := GalAbs.lift K F
  let a : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let b := (GalAbs.liftEquiv i).symm.toAlgHom.comp (a.restrictScalars K)
  have h (x : L) : i (b x) = a x := (GalAbs.liftEquiv i).apply_symm_apply _
  funext g
  rw [character_artin _ b]
  change ((U.galCoind K).ρ.pull (GalAbs.quotient b).toMonoidHom).character g = _
  refine congrFun (Representation.char_iso (Representation.coindSquare
    (AlgEquiv.restrictScalarsHom K) U.ρ (GalAbs.quotient a).toMonoidHom _
    (GalAbs.restrict i).toMonoidHom ?_ (GalAbs.quotient_surjective b)
    (AlgEquiv.restrictScalars_injective K) ?_)) g
  · intro τ
    ext x
    apply b.injective
    change b (GalAbs.quotient a τ x) = b (GalAbs.quotient b (GalAbs.restrict i τ) x)
    apply (show Function.Injective i from i.injective)
    rw [h, GalAbs.quotient_apply, GalAbs.quotient_apply, GalAbs.restrict_apply, h]
  · rintro σ ⟨τ, (ht : τ.restrictScalars K = GalAbs.quotient b σ)⟩
    refine (GalAbs.mem_range_restrict i σ).mpr (fun x ↦ ?_)
    rw [show GalAbs.embedding i x = b (algebraMap F L x) by
        apply (show Function.Injective i from i.injective); rw [h, a.commutes, GalAbs.embedding_commutes], ← GalAbs.quotient_apply, ← ht]
    exact congrArg b (τ.commutes x)

lemma dim_galCoind (U : FiniteRep ℂ Gal(L/F)) :
    (U.galCoind K).dim = Module.finrank K F * U.dim := by
  have h := congrFun (U.character_artin_galCoind K) 1
  rw [ArtinRep.character_one, ArtinRep.character_one, ArtinRep.dim_coind] at h
  exact Nat.cast_injective h

lemma index_gal :
    (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K)).range.index =
      Module.finrank K F := by
  let φ : Gal(L/F) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  have he : Nat.card φ.range = Module.finrank F L :=
    (Nat.card_congr (MonoidHom.ofInjective (f := φ)
      (AlgEquiv.restrictScalars_injective K)).symm.toEquiv).trans
      (IsGalois.card_aut_eq_finrank F L)
  change φ.range.index = _
  apply mul_right_cancel₀ (Nat.card_pos (α := φ.range)).ne'
  rw [Subgroup.index_mul_card, he, Module.finrank_mul_finrank, IsGalois.card_aut_eq_finrank]

end FiniteRep

namespace ArtinRep

private lemma inflate_larger {E M : Type} [Field E] [NumberField E]
    [Field M] [NumberField M] [Algebra F E] [Algebra F M]
    [IsGalois F E] [IsGalois F M]
    (U : FiniteRep ℂ Gal(E/F)) (i : E →ₐ[F] M) :
    ∃ V : FiniteRep ℂ Gal(M/F), U.artin = V.artin := by
  let j : M →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have h : (GalAbs.quotient j).ker ≤ U.artin.ρ.ker := by
    intro g hg
    have he : g ∈ (GalAbs.quotient (j.comp i)).ker :=
      (GalAbs.mem_quotient_ker ..).mpr (fun x ↦ (GalAbs.mem_quotient_ker ..).mp hg (i x))
    rw [GalAbs.quotient_ker_eq _ IsAlgClosed.lift] at he
    exact (congrArg U.ρ (show GalAbs.quotient _ g = 1 from he)).trans (map_one _)
  obtain ⟨ρ,hρ⟩ := exists_factor_of_surjective (GalAbs.quotient j).toMonoidHom
    (GalAbs.quotient_surjective j) U.artin.ρ h
  refine ⟨FiniteRep.of ρ, ?_⟩
  apply ArtinRep.mk.injEq .. |>.mpr
  exact congrArg FiniteRep.of hρ


omit [NumberField F] in
private lemma bigger (M : Type) [Field M] [NumberField M]
    [Algebra K M] [Algebra F M] [IsScalarTower K F M] :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (_ : Algebra K E) (_ : Algebra F E)
      (_ : IsScalarTower K F E) (_ : IsGalois K E),
      Nonempty (M →ₐ[F] E) := by
  let E := IntermediateField.normalClosure K M (AlgebraicClosure M)
  let := NumberField.of_module_finite K E
  let : Algebra F E := Algebra.compHom E (algebraMap F M)
  have : IsScalarTower F M E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K F E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply F M E, ← IsScalarTower.algebraMap_apply K F M,
      ← IsScalarTower.algebraMap_apply K M E]
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨⟩,
    ⟨IsScalarTower.toAlgHom F M E⟩⟩

/-- Every Artin representation over F is inflated from a level Galois even over K. -/
theorem exists_artin_over (A : ArtinRep F) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (_ : Algebra K E) (_ : Algebra F E)
      (_ : IsScalarTower K F E) (_ : IsGalois K E) (_ : IsGalois F E)
      (U : FiniteRep ℂ Gal(E/F)), A = U.artin := by
  obtain ⟨M,V,rfl⟩ := A.exists_artin
  let := NumberField.of_module_finite F M
  obtain ⟨E,_,_,_,_,_,_,⟨i⟩⟩ := bigger K (F := F) M
  have : IsGalois F E := IsGalois.tower_top_of_isGalois K F E
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inflate_larger V i⟩

end ArtinRep
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
