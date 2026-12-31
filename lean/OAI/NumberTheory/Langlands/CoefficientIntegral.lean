module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.Integral
import OAI.NumberTheory.Langlands.PComparison
import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Integrality via p-adic norms
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped NNReal

lemma norm_le_one_of_integer {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K}
    (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  let v : Valuation K ℝ≥0 := NormedField.valuation
  change v x ≤ 1
  exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp h.tower_top

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

lemma isIntegral_of_abv_finite_le_one {x : F}
    (h : ∀ v : FinPlace F, v.toPlace.abv x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v ↦ (FinPlace.abv_le_one_iff v x).mp (h v)
  exact y.2

lemma isIntegral_iff_padic_le_one (x : F) :
    IsIntegral ℤ x ↔ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (τ : F →+* QpBar ℓ), ‖τ x‖ ≤ 1 := by
  refine ⟨fun h _ _ τ ↦ norm_le_one_of_integer (h.map τ.toIntAlgHom), fun h ↦ ?_⟩
  apply isIntegral_of_abv_finite_le_one
  intro v
  rw [← v.toPlace.norm_algebraMap]
  let τ : v.Comp →ₐ[ℚ_[v.p.val]] QpBar v.p.val := IsAlgClosed.lift
  rw [← (isometry_of_isAlgebraic τ).norm_map_of_map_zero (map_zero τ)]
  exact h _ (τ.toRingHom.comp (algebraMap F v.Comp))

variable {p : ℕ} [Fact p.Prime]

open IntermediateField in
lemma isIntegral_of_padic_le_one {x : QpBar p} (hx : IsAlgebraic ℚ x)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (τ : QpBar p →+* QpBar ℓ), ‖τ x‖ ≤ 1) :
    IsIntegral ℤ x := by
  have := adjoin.finiteDimensional hx.isIntegral
  let : NumberField ℚ⟮x⟯ := @NumberField.mk _ _ _ this
  have : Countable ℚ⟮x⟯ := (Module.finBasis ℚ ℚ⟮x⟯).equivFun.injective.countable
  have h' : IsIntegral ℤ (AdjoinSimple.gen ℚ x) := by
    refine (isIntegral_iff_padic_le_one (AdjoinSimple.gen ℚ x)).mpr ?_
    intro ℓ _ τ
    obtain ⟨ι, hι⟩ := exists_padic_comparison ℚ⟮x⟯.val.toRingHom τ
    rw [← hι]
    exact h ℓ ι.toRingHom
  exact h'.map ℚ⟮x⟯.val.toRingHom.toIntAlgHom

end OAI.NumberTheory.Langlands
