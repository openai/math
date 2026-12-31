module

public import OAI.AlgebraicGeometry.Langlands.CFF.BerkoBasic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # Function field width bound -/

@[expose] public section

noncomputable section
open IntermediateField Set Polynomial

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem finite_gen [Curve k F] {t : F} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ F := by
  obtain ⟨x, hx, hfin⟩ := Curve.exists_gen (k := k) (F := F)
  have hx' : IsAlgebraic k⟮t⟯ x :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton hx ht
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic t)))
  let B := k⟮t⟯⟮x⟯
  have : FiniteDimensional k⟮t⟯ B := adjoin.finiteDimensional hx'.isIntegral
  have he : k⟮x⟯ ≤ B.restrictScalars k := adjoin_simple_le_iff.mpr (mem_adjoin_simple_self k⟮t⟯ x)
  let : Algebra k⟮x⟯ B := (IntermediateField.inclusion he).toAlgebra
  have : IsScalarTower k⟮x⟯ B F := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional B F := Module.Finite.of_restrictScalars_finite k⟮x⟯ _ _
  exact Module.Finite.trans B _

theorem transcendental_of_not_const [IsAlgClosed k] {x : F}
    (hx : ∀ a : k, algebraMap k F a ≠ x) : Transcendental k x := by
  intro h
  have : FiniteDimensional k k⟮x⟯ := adjoin.finiteDimensional h.isIntegral
  obtain ⟨a, ha⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) |>.2 (AdjoinSimple.gen k x)
  exact hx a (congrArg Subtype.val ha)

open scoped Algebra nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

/-- Independence modulo the parameter implies independence over the rational field. -/
theorem width {ι : Type*} (R : Subalgebra k F) (t : R) (ht : (t : F) ≠ 0) (v : ι → R)
    (hv : ∀ (s : Finset ι) (c : ι → k), t ∣ ∑ i ∈ s, c i • v i → ∀ i ∈ s, c i = 0) :
    LinearIndependent k⟮(t : F)⟯ (fun i ↦ (v i : F)) := by
  let T := (t : F)
  apply LinearIndependent.localization _ k[T]⁰
  rw [linearIndependent_iff']
  intro s c hc i hi
  have poly (n : ℕ) (p : ι → k[X]) (hp : ∑ i ∈ s, aeval t (p i) * v i = 0) :
      ∀ i ∈ s, (p i).coeff n = 0 := by
    induction n generalizing p
    all_goals
      have H : t * (∑ i ∈ s, aeval t (p i).divX * v i) + ∑ i ∈ s, (p i).coeff 0 • v i = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        convert hp using 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have Q := congrArg (aeval t) (divX_mul_X_add (p i))
        simp only [map_add, map_mul, aeval_X, aeval_C] at Q
        rw [← Q, Algebra.smul_def]
        ring
      have he := hv s (fun i ↦ (p i).coeff 0)
        ⟨-_, (eq_neg_of_add_eq_zero_right H).trans (mul_neg ..).symm⟩
    · exact he
    · rename_i n ih
      have ez : ∑ i ∈ s, (p i).coeff 0 • v i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [he i hi, zero_smul]
      rw [ez, add_zero] at H
      simpa only [coeff_divX] using ih (fun i ↦ (p i).divX)
        ((mul_eq_zero.mp H).resolve_left (fun h ↦ ht (congrArg Subtype.val h)))
  choose p hp using fun i ↦ show (c i : F) ∈ (aeval T : k[X] →ₐ[k] F).range from
    Algebra.adjoin_singleton_eq_range_aeval k T ▸ (c i).property
  have e : ∑ i ∈ s, aeval t (p i) * v i = 0 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    simp only [map_sum, map_mul, map_zero, ← aeval_algHom_apply]
    change ∑ i ∈ s, aeval T (p i) * (v i : F) = 0
    have hp' (j) : aeval T (p j) = (c j : F) := hp j
    simp_rw [hp']
    exact hc
  have : p i = 0 := ext fun n ↦ by rw [poly n p e i hi, coeff_zero]
  exact Subtype.ext ((hp i).symm.trans (by rw [this, map_zero]; rfl))

end OAI.AlgebraicGeometry.Langlands.CFF
