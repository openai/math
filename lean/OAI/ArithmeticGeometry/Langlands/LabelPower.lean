module

public import OAI.ArithmeticGeometry.Langlands.LabelBalanced.Balanced
public import OAI.NumberTheory.Langlands.Embedding
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# The unit criterion for algebraic Hecke characters

Given balanced labels, the corresponding product of powers has finite image on global units.
This allows extending (with inverse) to a smooth character of the ideles.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open NumberField

variable {F A B : Type} [Field F] [NumberField F] [Field A] [CharZero A]
  [Field B] [CharZero B]

/-- The product of powers on principal elements, with the specified labels. -/
def labelPower (k : (F →+* A) → ℤ) : Fˣ →* Aˣ :=
  ∏ τ : F →+* A, Units.map τ ^ k τ

lemma labelPower_val (k : (F →+* A) → ℤ) (x : Fˣ) :
    (labelPower k x : A) = ∏ τ, τ x ^ k τ := by
  simp [labelPower]

variable [IsAlgClosed A]
lemma labelPower_map (k : (F →+* A) → ℤ) (ι : A →+* B) (x : Fˣ) :
    Units.map ι (labelPower k x) = labelPower (k ∘ (embComp F ι).symm) x := by
  ext
  change ι _ = _
  simp only [labelPower_val, map_prod, map_zpow₀]
  exact Fintype.prod_equiv (embComp F ι) _ _ fun τ => by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rfl


namespace LabelBalanced

variable {k : (F →+* A) → ℤ} {w : ℤ}

lemma map (h : LabelBalanced k w) (ι : A →+* B) :
    LabelBalanced (k ∘ (embComp F ι).symm) w := by
  intro j τ υ he
  apply h (j.comp ι)
  simpa only [RingHom.comp_apply, comp_embComp_symm_apply]

lemma norm_labelPower_sq (h : LabelBalanced k w) (ι : A →+* ℂ) (x : Fˣ) :
    ‖ι (labelPower k x)‖ ^ 2 = (↑|Algebra.norm ℚ (x : F)| : ℝ) ^ w := by
  simp only [labelPower_val, map_prod, map_zpow₀, norm_prod, norm_zpow, sq]
  rw [show (↑|Algebra.norm ℚ (x : F)| : ℝ) = ∏ τ : F →+* A, ‖ι (τ x)‖ from ?_]
  · conv_lhs =>
      rhs
      rw [← Equiv.prod_comp (embConj F ι)]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [map_embConj, Complex.norm_conj, ← zpow_add₀, h ι τ _ (map_embConj _ _ _)]
    simp
  · rw [Rat.cast_abs, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_ratCast,
      ← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod]
    symm
    exact Fintype.prod_equiv ((embComp F ι).trans (RingHom.equivRatAlgHom F ℂ)) _ _ fun τ => rfl


open IntermediateField Cardinal

omit [IsAlgClosed A] in
lemma labelPower_mem_normalClosure (k : (F →+* A) → ℤ) (x : Fˣ) :
    (labelPower k x : A) ∈ normalClosure ℚ F A := by
  rw [labelPower_val]
  exact prod_mem fun τ _ => zpow_mem
    (τ.toRatAlgHom.fieldRange_le_normalClosure ⟨_, rfl⟩) _

/-- The unit criterion, via Kronecker in the normal closure. -/
theorem finite_labelPower_units (h : LabelBalanced k w) (ι : A →+* ℂ) :
    (Set.range fun x : (𝓞 F)ˣ => labelPower k (Units.map (algebraMap (𝓞 F) F) x)).Finite := by
  let E := normalClosure ℚ F A
  have : NumberField E := .of_module_finite ℚ _
  apply Set.Finite.of_finite_image (f := Units.val) _ Units.val_injective.injOn
  apply ((Embeddings.finite_of_norm_le E ℂ 1).image E.val).subset
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  let y : Fˣ := Units.map (algebraMap (𝓞 F) F) x
  refine ⟨⟨_, labelPower_mem_normalClosure k y⟩, ⟨?_, ?_⟩, rfl⟩
  · apply (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp
    change IsIntegral ℤ (labelPower k y : A)
    rw [labelPower_val]
    apply IsIntegral.prod
    intro τ _
    rw [← map_zpow₀]
    change IsIntegral ℤ (τ ((x : F) ^ k τ))
    rw [← NumberField.Units.coe_zpow]
    exact (x ^ k τ).val.isIntegral_coe.map τ.toRatAlgHom

  · intro τ
    have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
    obtain ⟨σ, hσ⟩ := exists_countable_comparison (ι.comp E.val.toRingHom) τ
      (by rw [mk_complex]; exact aleph0_lt_continuum) rfl
    rw [← hσ]
    change ‖(σ.toRingHom.comp ι) (labelPower k y)‖ ≤ 1
    apply le_of_sq_le_sq _ zero_le_one
    rw [h.norm_labelPower_sq]
    change (↑|Algebra.norm ℚ (x : F)| : ℝ) ^ w ≤ _
    rw [NumberField.Units.norm]
    simp

end LabelBalanced
end OAI.ArithmeticGeometry.Langlands
