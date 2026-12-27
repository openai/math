module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Core

/-!
# A compositum of coprime degrees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
open Common Function Module
open scoped TensorProduct

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  [IsGalois ℚ L]

private theorem pushed_galois {M : Type} [Field M] [NumberField M] [Algebra F M] [Algebra L M]
    (h : RingPushout (algebraMap ℚ F) (algebraMap ℚ L) (algebraMap F M) (algebraMap L M))
    (hd : finrank F M = finrank ℚ L) : IsGalois F M := by
  have lifts (σ : Gal(L/ℚ)) :
      ∃ τ : Gal(M/F), ∀ x, τ (algebraMap L M x) = algebraMap L M (σ x) := by
    let j := (algebraMap L M).comp σ.toRingEquiv.toRingHom
    let u := h.desc (algebraMap F M) j (Subsingleton.elim ..)
    let v : M →ₐ[F] M := { u with commutes' := DFunLike.congr_fun h.desc_left }
    refine ⟨AlgEquiv.ofBijective v v.bijective, fun x => ?_⟩
    change (u.comp (algebraMap L M)) x = j x
    exact DFunLike.congr_fun h.desc_right x
  choose f hf using lifts
  have hi : Injective f := by
    intro σ τ e
    ext x
    apply (algebraMap L M).injective
    rw [← hf, ← hf, e]
  refine IsGalois.of_card_aut_eq_finrank F M (le_antisymm ?_ ?_)
  · rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · rw [hd, ← IsGalois.card_aut_eq_finrank ℚ L]
    exact Nat.card_le_card_of_injective _ hi

theorem compositum (j : L →ₐ[ℚ] AlgebraicClosure F)
    (h : Nat.Coprime (finrank ℚ L) (finrank ℚ F)) :
    let M := IntermediateField.adjoin F (Set.range j)
    ∃ (_ : NumberField M) (_ : IsGalois F M) (_ : Algebra L M),
      finrank F M = finrank ℚ L ∧
      RingPushout (algebraMap ℚ F) (algebraMap ℚ L) (algebraMap F M) (algebraMap L M) := by
  intro M
  have hj (x : L) : j x ∈ M := IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  let : Algebra L M := (j.toRingHom.codRestrict M hj).toAlgebra
  let f : F ⊗[ℚ] L →ₐ[F] M := Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (IsScalarTower.toAlgHom ℚ L M) (fun _ _ => Commute.all _ _)
  have hf (x : L) : f (1 ⊗ₜ x) = algebraMap L M x := by
    simp [f]
  have hs : Surjective f := by
    have hsub : Set.range j ⊆ (M.val.comp f).range := by
      rintro _ ⟨x, rfl⟩
      exact ⟨1 ⊗ₜ x, congrArg M.val (hf x)⟩
    have hl : M.toSubalgebra ≤ (M.val.comp f).range := by
      unfold M
      rw [IntermediateField.adjoin_toSubalgebra]
      exact Algebra.adjoin_le hsub
    intro y
    obtain ⟨x, hx⟩ := hl y.prop
    exact ⟨x, Subtype.ext hx⟩
  have : FiniteDimensional F M := Module.Finite.of_surjective f.toLinearMap hs
  have : NumberField M := NumberField.of_module_finite F M
  have hd : finrank F M = finrank ℚ L := by
    apply le_antisymm
    · rw [← finrank_baseChange (R := F) (S := ℚ)]
      exact f.toLinearMap.finrank_le_finrank_of_surjective hs
    · apply Nat.le_of_dvd finrank_pos
      apply h.dvd_of_dvd_mul_left
      rw [finrank_mul_finrank, ← finrank_mul_finrank ℚ L M]
      exact dvd_mul_right _ _
  have hi : Injective f :=
    (f.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hd, finrank_baseChange])).mpr hs
  let e := AlgEquiv.ofBijective f ⟨hi, hs⟩
  have hp : RingPushout (algebraMap ℚ F) (algebraMap ℚ L) (algebraMap F M) (algebraMap L M) :=
    (RingPushout.tensorProduct ℚ F L).ofEquiv e.toRingEquiv
      (RingHom.ext e.commutes) (RingHom.ext hf)
  exact ⟨inferInstance, pushed_galois hp hd, inferInstance, hd, hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
