module

import OAI.NumberTheory.Langlands.PlacesFrobenius
import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.ArithmeticGeometry.Langlands.PlaceNorm

/-!
Embedding realizing a given finite place.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

private theorem exists_embedding_galois [IsGalois ℚ K] (v : FinPlace K)
    (hp : v.p.val = p) : ∃ σ : K →+* Cp p, PlaceNorm v σ := by
  let σ : K →+* Cp p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨w,hw⟩ := PlaceNorm.exists_place σ
  have e : w.restrict (algebraMap ℚ K) = v.restrict (algebraMap ℚ K) :=
    FinPlace.p_injective (by
      rw [FinPlace.p_restrict, FinPlace.p_restrict]
      exact Subtype.ext (hw.prime.trans hp.symm))
  obtain ⟨g,rfl⟩ := FinPlace.exists_smul_eq e
  exact ⟨_, hw.restrict g.symm.toRingHom⟩

theorem PlaceNorm.exists_embedding (v : FinPlace K) (hp : v.p.val = p) :
    ∃ σ : K →+* Cp p, PlaceNorm v σ := by
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  have ig : IsGalois ℚ L := by
    have : IsAlgClosure ℚ (AlgebraicClosure K) :=
      ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K _⟩
    have : Normal ℚ L := normalClosure.normal ..
    constructor
  let : NumberField L := {}
  obtain ⟨w, rfl⟩ := FinPlace.restrict_surjective (algebraMap K L) v
  rw [FinPlace.p_restrict] at hp
  obtain ⟨σ,hσ⟩ := exists_embedding_galois w hp
  exact ⟨_, hσ.restrict (algebraMap K L)⟩

end OAI.ArithmeticGeometry.Langlands
