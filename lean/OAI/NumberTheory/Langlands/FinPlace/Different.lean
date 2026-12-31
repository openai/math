module

public import OAI.NumberTheory.Langlands.FinPlace.RelativeDifferent
public import OAI.NumberTheory.Langlands.AbsoluteIndices
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import OAI.NumberTheory.Langlands.Place.Map
import OAI.NumberTheory.Langlands.RatComp

/-! Absolute different and discriminant product formula. -/

public section

open NumberField Filter
open scoped nonZeroDivisors OAI.NumberTheory.Langlands.Place.CompAlgebra

namespace OAI.NumberTheory.Langlands.FinPlace

open Analysis.Langlands

lemma absDiffExp_rat (v : FinPlace ℚ) : absDiffExp v.Comp = 0 := by
  let p := v.p.val
  rw [absDiffExp_eq v.Comp p]
  let := normedAlgebraOfIsometry (v.ratCompEquiv p).toAlgEquiv.toRingEquiv.toRingHom
    (Isometry.of_dist_eq fun x y => by
      change dist (v.ratCompEquiv p x) (v.ratCompEquiv p y) = _
      rw [dist_eq_norm, ← map_sub, norm_ratCompEquiv, ← dist_eq_norm])
  let k := ℚ_[p]
  have hd : diffExp k k = 0 :=
    (Nat.mul_eq_zero.mp (by have := diffExp_tower k k k; omega)).resolve_left
      (ramIndex_pos k k).ne'
  rw [diffExp_tower k v.Comp k, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at hd
  exact hd.2.resolve_left (ramIndex_pos _ _).ne'

variable {K : Type} [Field K] [NumberField K]

lemma different_rat : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
  rw [← Ideal.absNorm_eq_one_iff, absNorm_differentIdeal ℚ, discr_rat]; rfl

lemma different_eq_rel_rat :
    differentIdeal ℤ (𝓞 K) = differentIdeal (𝓞 ℚ) (𝓞 K) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 ℚ),
    different_rat, Ideal.map_top, Ideal.mul_top]

lemma diffExp_rat (v : FinPlace K) :
    diffExp (v.restrict (algebraMap ℚ K)).Comp v.Comp = absDiffExp v.Comp := by
  have : Fact (v.restrict (algebraMap ℚ K) = v.restrict (algebraMap ℚ K)) := ⟨rfl⟩
  rw [absDiffExp_tower (v.restrict (algebraMap ℚ K)).Comp v.Comp,
    absDiffExp_rat, mul_zero, add_zero]

lemma multiplicity_different (v : FinPlace K) :
    multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) = absDiffExp v.Comp := by
  rw [different_eq_rel_rat, multiplicity_rel_different, diffExp_rat]

lemma mem_codifferent (x : K) :
    x ∈ (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ ↔
      ∀ v : FinPlace K, ↑(-(absDiffExp v.Comp : ℤ)) ≤ ord _ (algebraMap K v.Comp x) := by
  simp only [different_eq_rel_rat, mem_rel_codifferent, diffExp_rat]

lemma eventually_multiplicity {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∀ᶠ v : FinPlace K in cofinite, multiplicity v.asIdeal I = 0 :=
  (Ideal.finite_factors hI).subset fun v hv =>
    (multiplicity_ne_zero (.of_not_isUnit (by simpa using v.isPrime.ne_top) hI)).mp hv

lemma absNorm_finprod {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    I.absNorm = ∏ᶠ v : FinPlace K, v.q ^ multiplicity v.asIdeal I := by
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
  rw [map_finprod]
  · exact finprod_congr fun v => map_pow ..
  · change ∀ᶠ v : FinPlace K in cofinite, v.asIdeal ^ multiplicity v.asIdeal I = 1
    filter_upwards [eventually_multiplicity hI] with v hv
    rw [hv, pow_zero]

variable (K)

lemma eventually_absDiffExp : ∀ᶠ v : FinPlace K in cofinite, absDiffExp v.Comp = 0 := by
  simp_rw [← multiplicity_different]
  exact eventually_multiplicity differentIdeal_ne_bot

lemma natAbs_discr :
    (discr K).natAbs = ∏ᶠ v : FinPlace K, v.q ^ absDiffExp v.Comp := by
  simp_rw [← absNorm_differentIdeal K (𝓞 K), absNorm_finprod differentIdeal_ne_bot,
    multiplicity_different]

lemma log_discr :
    Real.log |(discr K : ℝ)| =
      ∑ᶠ v : FinPlace K, absDiffExp v.Comp * Real.log v.q := by
  rw [← Int.cast_abs, ← Nat.cast_natAbs, natAbs_discr, Nat.cast_finprod', Real.log_finprod]
  · simp only [Nat.cast_pow, Real.log_pow]
  · intro v
    exact_mod_cast pow_pos v.q_pos _

end OAI.NumberTheory.Langlands.FinPlace
