module

public import OAI.NumberTheory.BirchSwinnertonDyer.ArtinCoind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Relation
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.CoindCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition

/-!
# Characters and coinduction for Artin representations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation ComplexConjugate
open _root_.Representation Representation

namespace BSD.Common.ArtinRep

variable (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]

section Extension

variable [Algebra K F]

attribute [local instance] restrict_finiteIndex

variable {K F}

/-- Independence of the chosen prolongation. -/
lemma coindWith_equiv (A : ArtinRep F) (i j : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :
    Nonempty ((A.coindWith i).ρ ≃ᵣ (A.coindWith j).ρ) := by
  obtain ⟨σ,hσ⟩ := exists_gal_precomp i j
  refine ⟨coindConj _ _ _ σ (fun τ => ?_)⟩
  change GalAbs.restrict i τ * σ = σ * GalAbs.restrict j τ
  rw [GalAbs.restrict_conj j i σ hσ]
  simp

lemma character_coind_with (A : ArtinRep F) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :
    (A.coind K).character = induceCharacter (GalAbs.restrict i).toMonoidHom A.character :=
  (char_iso (A.coindWith_equiv _ i).some).trans
    (character_coind _ _ (GalAbs.restrict_injective i))

variable (K)

lemma character_coind_eq {A B : ArtinRep F} (h : A.character = B.character) :
    (A.coind K).character = (B.coind K).character := by
  simp_rw [character_coind_with _ (GalAbs.lift K F), h]

theorem Combo.coind_aux {A : ArtinRep F} {ι : Type} [Fintype ι] {B : ι → ArtinRep F} {c : ι → ℤ}
    (h : Combo A B c) :
    Combo (A.coind K) (fun i => (B i).coind K) c := by
  have he : A.character = ∑ i, (c i : ℂ) • (B i).character := by
    ext x; simpa using h x
  intro g
  simp [character_coind_with _ (GalAbs.lift K F), he]

theorem Conj.coind_aux {A B : ArtinRep F} (h : Conj A B) :
    Conj (A.coind K) (B.coind K) := by
  intro g
  rw [character_coind_with _ (GalAbs.lift K F), character_coind_with _ (GalAbs.lift K F),
    show A.character = conj ∘ B.character from funext h, induceCharacter_map]

variable [IsGalois K F]

omit [NumberField K] [NumberField F] in
lemma range_restrict_eq_ker (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (j : F →ₐ[K] AlgebraicClosure K) :
    (GalAbs.restrict i).range = (GalAbs.quotient j).ker := by
  rw [GalAbs.quotient_ker_eq j (GalAbs.embedding i)]
  ext σ
  rw [GalAbs.mem_range_restrict, GalAbs.mem_quotient_ker]

variable (F)

lemma character_coind_triv_galois (j : F →ₐ[K] AlgebraicClosure K) (g : GalAbs K)
    [Decidable (GalAbs.quotient j g = 1)] :
    ((triv F).coind K).character g =
      if GalAbs.quotient j g = 1 then (Module.finrank K F : ℂ) else 0 := by
  classical
  let i := GalAbs.lift K F
  have : (GalAbs.restrict i).toMonoidHom.range.Normal := by
    rw [range_restrict_eq_ker _ i j]
    infer_instance
  rw [character_coind_with (triv F) i,
    show (triv F).character = 1 from funext character_triv, induceCharacter_one_normal,
    GalAbs.index_range_restrict i, range_restrict_eq_ker _ i j]
  simp

theorem regular_aux :
    Combo ((triv F).coind K)
      (fun r : Irr Gal(F/K) => r.artin) (fun r => (r.d : ℤ)) := by
  classical
  intro g
  let j : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  rw [character_coind_triv_galois _ _ j]
  simp [Irr.character_artin _ j, Irr.sum_d_mul_char, ← IsGalois.card_aut_eq_finrank]

end Extension

lemma coind_self_equiv (A : ArtinRep K) : Nonempty ((A.coind K).ρ ≃ᵣ A.ρ) := by
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure K := .id K _
  obtain ⟨e⟩ := A.coindWith_equiv (GalAbs.lift K K) i
  refine ⟨e.trans ?_⟩
  change Representation.coind (GalAbs.restrict i).toMonoidHom A.ρ ≃ᵣ A.ρ
  have he : (GalAbs.restrict i).toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun σ => AlgEquiv.ext fun x => GalAbs.restrict_apply i σ x
  rw [he]
  exact coindId _

variable {L : Type} [Field L] [NumberField L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L]

lemma coind_coind_equiv (A : ArtinRep L) :
    Nonempty (((A.coind F).coind K).ρ ≃ᵣ (A.coind K).ρ) := by
  let i := GalAbs.lift K F
  let j := GalAbs.lift F L
  let k := (j.restrictScalars K).comp i
  have he : (GalAbs.restrict i).toMonoidHom.comp (GalAbs.restrict j).toMonoidHom =
      (GalAbs.restrict k).toMonoidHom := by
    refine MonoidHom.ext fun σ => AlgEquiv.ext fun x => k.injective ?_
    change j (i (GalAbs.restrict i (GalAbs.restrict j σ) x)) =
      k (GalAbs.restrict k σ x)
    rw [GalAbs.restrict_apply, GalAbs.restrict_apply, GalAbs.restrict_apply]
    rfl
  refine ⟨(coindTrans _ _ _).trans ?_⟩
  rw [he]
  exact (A.coindWith_equiv k _).some

lemma character_coind_coind (A : ArtinRep L) :
    ((A.coind F).coind K).character = (A.coind K).character :=
  char_iso (A.coind_coind_equiv K F).some

end BSD.Common.ArtinRep

end OAI.NumberTheory.BirchSwinnertonDyer
