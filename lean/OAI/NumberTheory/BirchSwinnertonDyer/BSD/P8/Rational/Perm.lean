module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Permutation twists

For F/K finite Galois, a subgroup H and E=F^H, the coset representation
inflated via the map G_K ↠ Gal(F/K) has point stabilizer the image of G_E
(with compatible embeddings).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open GalAbs IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable [IsGalois K F] [FiniteDimensional K F]

omit [FiniteDimensional K F] in
/-- Version also usable for the extension F/K itself (H trivial). -/
theorem exists_restrict_aux (i : F →ₐ[K] AlgebraicClosure K)
    (H : Subgroup Gal(F/K)) {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]
    (f : E →ₐ[K] F) (h : ∀ σ, σ ∈ H ↔ ∀ x, σ (f x) = f x) :
    ∃ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure E,
      (restrict j).range = H.comap (quotient i) := by
  obtain ⟨j, hj⟩ := embedding_surjective (i.comp f)
  refine ⟨j, ?_⟩
  ext σ
  rw [mem_range_restrict, hj, Subgroup.mem_comap, h]
  simp_rw [AlgHom.comp_apply, ← quotient_apply]
  exact forall_congr' (fun _ => i.injective.eq_iff)

theorem exists_restrict (i : F →ₐ[K] AlgebraicClosure K)
    (H : Subgroup Gal(F/K)) :
    ∃ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (fixedField H),
      (restrict j).range = H.comap (quotient i) := by
  refine exists_restrict_aux i H (fixedField H).val (fun σ => ?_)
  conv_lhs => rw [← fixingSubgroup_fixedField H]
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x => h x x.property, fun h x hx => h ⟨x, hx⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
