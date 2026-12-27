module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak.Weak

/-!
# Descent to finite coefficient fields

A weakly continuous function on a compact space has finite-dimensional
span; multiplicativity then gives an honest local coefficient field.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

open Function

open IntermediateField

variable {K : Type} [Field K] [NumberField K]
variable {ℓ : Primes} [Algebra ℚ_[ℓ] ℂ] {θ : GalAbs K →* ℂ}

private lemma Weak.finite (h : Weak ℓ θ) :
    ∃ B : IntermediateField ℚ_[ℓ] ℂ, FiniteDimensional ℚ_[ℓ] B ∧
      Set.range θ ⊆ B := by
  let S := Algebra.adjoin ℚ_[ℓ] (MonoidHom.mrange θ : Set ℂ)
  have hs : FiniteDimensional ℚ_[ℓ] S := by
    change FiniteDimensional ℚ_[ℓ] S.toSubmodule
    unfold S
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
    exact BSDSpec.Trace.Weak.finite_span (ℓ := ℓ) (f := θ) h
  exact ⟨Algebra.IsAlgebraic.toIntermediateField S, hs,
    (Algebra.subset_adjoin (R := ℚ_[ℓ]) (s := Set.range θ))⟩

variable {k : Type} [Field k] [Algebra k ℂ] [Algebra k ℚ_[ℓ]] [IsScalarTower k ℚ_[ℓ] ℂ]

private lemma join_number_field (E : IntermediateField k ℂ) [FiniteDimensional k E] :
    ∃ B : IntermediateField ℚ_[ℓ] ℂ, FiniteDimensional ℚ_[ℓ] B ∧
      E ≤ B.restrictScalars k := by
  let b := Module.finBasis k E
  let B := adjoin ℚ_[ℓ] (Set.range (E.val ∘ b))
  refine ⟨B, finiteDimensional_adjoin ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ((Algebra.IsIntegral.isIntegral (R := k) (b i)).map E.val).tower_top
  · suffices ∀ x : E, E.val x ∈ B.restrictScalars k from fun x hx => this ⟨x, hx⟩
    intro x
    rw [← b.sum_repr x, map_sum]
    apply sum_mem
    intro i _
    change (b.repr x i) • E.val (b i) ∈ B.restrictScalars k
    apply IntermediateField.smul_mem
    change E.val (b i) ∈ B
    exact subset_adjoin _ _ ⟨i, rfl⟩

/-- There are arbitrarily large local coefficient fields. -/
lemma local_large (B : IntermediateField ℚ_[ℓ] ℂ) [FiniteDimensional ℚ_[ℓ] B] :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : LocalFld F)
        (_ : NormedAlgebra ℚ_[ℓ] F) (_ : FiniteDimensional ℚ_[ℓ] F)
        (h : F →ₐ[ℚ_[ℓ]] ℂ),
      (B : Set ℂ) ⊆ Set.range h := by
  suffices ∀ (E : Type) [Field E] [CharZero E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
      (h : E →ₐ[ℚ_[ℓ]] ℂ), (B : Set ℂ) ⊆ Set.range h → _ from
    this B B.val (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  intro E _ _ _ _ h hs
  let := spectralNorm.normedField ℚ_[ℓ] E
  let := spectralNorm.normedAlgebra ℚ_[ℓ] E
  let : NontriviallyNormedField E := .mk (by
    obtain ⟨x, hx⟩ := NormedField.exists_lt_norm ℚ_[ℓ] 1
    exact ⟨algebraMap ℚ_[ℓ] E x, by rwa [norm_algebraMap']⟩)
  let : IsUltrametricDist E :=
    .isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := ℚ_[ℓ]))
  let := FiniteDimensional.proper ℚ_[ℓ] E
  exact ⟨E, inferInstance, ⟨⟩, inferInstance, inferInstance, h, hs⟩

lemma lift_units {F : Type} [Field F] [Algebra ℚ_[ℓ] F] (h : F →ₐ[ℚ_[ℓ]] ℂ)
    {G : Type*} [Group G] (u : G →* ℂ) (hu : ∀ x, u x ∈ Set.range h) :
    ∃ a : G →* Fˣ, ∀ x, h (a x) = u x := by
  choose b hb using hu
  let v : G →* F :=
    { toFun := b
      map_one' := h.injective (by simp [hb])
      map_mul' := fun _ _ => h.injective (by simp [hb]) }
  exact ⟨v.toHomUnits, hb⟩

omit [NumberField K] in
lemma lift_weak_iff {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F]
    [FiniteDimensional ℚ_[ℓ] F] (h : F →ₐ[ℚ_[ℓ]] ℂ) (a : GalAbs K →* Fˣ)
    (ha : ∀ x, h (a x) = θ x) :
    Weak ℓ θ ↔ Continuous a := by
  constructor
  · intro hw
    have c : Continuous (Units.val ∘ a) :=
      BSDSpec.Trace.Weak.continuous_lift h.toLinearMap h.injective
        (BSDSpec.Trace.Weak.congr (ℓ := ℓ) (f := θ) hw (fun x => (ha x).symm))
    refine Units.continuous_iff.mpr ⟨c, ?_⟩
    simp_rw [← map_inv]
    exact c.comp continuous_inv
  · intro c L
    simp_rw [comp_def, ← ha]
    exact (L.comp h.toLinearMap).continuous_of_finiteDimensional.comp
      (Units.continuous_val.comp c)

lemma Weak.descend (hw : Weak ℓ θ) (E : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ E] :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : LocalFld F)
        (_ : NormedAlgebra ℚ_[ℓ] F) (_ : FiniteDimensional ℚ_[ℓ] F)
        (h : F →ₐ[ℚ_[ℓ]] ℂ) (a : GalAbs K →* Fˣ),
      (E : Set ℂ) ⊆ Set.range h ∧ (∀ x, h (a x) = θ x) ∧ Continuous a := by
  obtain ⟨B, _, hb⟩ := hw.finite
  obtain ⟨B', _, hb'⟩ := join_number_field (ℓ := ℓ) E
  obtain ⟨F, n, l, r, d, h, hh⟩ := local_large (B ⊔ B')
  obtain ⟨a, ha⟩ := lift_units h θ fun x =>
    hh ((show B ≤ B ⊔ B' from le_sup_left) (hb ⟨x, rfl⟩))
  refine ⟨F, n, l, r, d, h, a, ?_, ha, (lift_weak_iff h a ha).mp hw⟩
  intro x hx
  exact hh ((show B' ≤ B ⊔ B' from le_sup_right) (hb' hx))

lemma exists_coeff (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ] (E : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ E] :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : LocalFld F)
        (_ : NormedAlgebra ℚ_[ℓ] F) (_ : FiniteDimensional ℚ_[ℓ] F)
        (h : F →ₐ[ℚ_[ℓ]] ℂ),
      (E : Set ℂ) ⊆ Set.range h := by
  obtain ⟨B, _, hb⟩ := join_number_field (ℓ := ℓ) E
  obtain ⟨F, n, l, r, d, h, hh⟩ := local_large B
  exact ⟨F, n, l, r, d, h, fun _ hx => hh (hb hx)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
