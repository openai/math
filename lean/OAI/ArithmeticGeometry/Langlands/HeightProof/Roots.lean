module

public import OAI.ArithmeticGeometry.Langlands.HeightProof.Operations
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Order.Hom.Lattice

/-!
# Height bound for polynomial roots

Given `p = (X-r) q`, consider the tuple of coefficients of `q`, tensored
with `(r,1)`, scaled by the common leading coefficient of `q` and `p`.
Each entry is a difference of two products of a `q` coefficient by a `p`
coefficient. Bounding projective heights and cancelling the height of `q`
gives the bound with `log 2`.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.HeightProof

open NumberTheory.Langlands

open NumberField Real Finset Height Module

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
variable {ι : Type} [Finite ι]

open AdmissibleAbsValues in
private lemma finiteSupport {x : ι → E} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal => ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {i // x i ≠ 0} := nonempty_subtype.mpr (Function.ne_iff.mp hx)
  simp_rw [Finite.iSup_eq_iSup_subtype hx]
  exact .iSup (fun i => hasFiniteMulSupport i.prop)

open Multiset AdmissibleAbsValues in
private lemma difference_le {κ : Type} [Finite κ] {x : ι → E} {y : κ → E}
    (hx : x ≠ 0) (h : ∀ k, ∃ i j, y k = x i - x j) :
    logHeight y ≤ finrank ℚ E * log 2 + logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← totalWeight_eq_finrank,
    ← log_pow, ← log_mul (by positivity) (mulHeight_ne_zero _)]
  apply log_le_log (mulHeight_pos _)
  by_cases hy : y = 0
  · rw [hy, mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_mulHeight x)
  have : Nonempty κ := ⟨(Function.ne_iff.mp hy).choose⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hy, totalWeight, ← prod_replicate,
    ← map_const, ← mul_assoc, ← prod_map_mul]
  simp only [Function.const_apply]
  apply mul_le_mul
  · apply prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
    intro v _
    apply ciSup_le
    intro k
    obtain ⟨i, j, e⟩ := h k
    rw [two_mul, e, sub_eq_add_neg]
    refine (v.add_le _ _).trans ?_
    rw [v.map_neg]
    exact add_le_add (Finite.le_ciSup_of_le i le_rfl) (Finite.le_ciSup_of_le j le_rfl)
  · apply finprod_le_finprod₀ (finiteSupport hy)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (finiteSupport hx)
    intro v
    apply ciSup_le
    intro k
    obtain ⟨i, j, e⟩ := h k
    rw [e, sub_eq_add_neg]
    refine (isNonarchimedean _ v.prop _ _).trans ?_
    rw [v.val.map_neg]
    exact max_le (Finite.le_ciSup_of_le i le_rfl) (Finite.le_ciSup_of_le j le_rfl)
  · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact prod_map_nonneg fun v _ =>
      mul_nonneg (by norm_num) (Real.iSup_nonneg_of_nonnegHomClass v _)

private lemma tuple_le {ι : Type} [Fintype ι] (x : ι → E) :
    logHeight x ≤ ∑ i, logHeight₁ (x i) := by
  classical
  simp_rw [logHeight₁_eq_logHeight]
  rw [← logHeight_fun_prod_eq (fun i => show ![x i, 1] ≠ 0 by simp)]
  let f (i j : ι) : Fin 2 := if i = j then 0 else 1
  apply le_trans _ (logHeight_comp_le f _)
  apply le_of_eq
  congr 1
  ext i
  symm
  rw [Function.comp_apply, prod_eq_single i]
  · simp [f]
  · intro j _ hj
    simp [f, Ne.symm hj]
  · simp

open Polynomial

private noncomputable def coords (p : E[X]) : Option p.support → E
  | none => 0
  | some i => p.coeff i

omit [NumberField E] in
private lemma has_coord (p : E[X]) (n : ℕ) : ∃ i, coords p i = p.coeff n := by
  by_cases h : p.coeff n = 0
  · exact ⟨none, h.symm⟩
  · exact ⟨some ⟨n, mem_support_iff.mpr h⟩, rfl⟩

private lemma coords_le (p : E[X]) :
    logHeight (coords p) ≤ ∑ i ∈ p.support, logHeight₁ (p.coeff i) := by
  refine (tuple_le _).trans_eq ?_
  rw [Fintype.sum_option]
  simp only [coords, logHeight₁_zero, zero_add]
  exact sum_attach p.support (logHeight₁ <| p.coeff ·)

omit [NumberField E] in
private lemma recurrence {p q : E[X]} {x : E} (h : p = (X - C x) * q)
    (i : Option q.support) :
    ∃ j k, coords q i * x = coords q j - coords p k := by
  cases i with
  | none => exact ⟨none, none, by simp [coords]⟩
  | some i =>
    obtain ⟨k, hk⟩ := has_coord p i
    obtain ⟨j, hj⟩ : ∃ j, coords q j = (X * q).coeff i := by
      cases (i : ℕ)
      · exact ⟨none, by simp [coords]⟩
      · rw [coeff_X_mul]; exact has_coord q _
    refine ⟨j, k, ?_⟩
    rw [hk, hj, h, sub_mul, coeff_sub, coeff_C_mul, sub_sub_cancel]
    exact mul_comm _ _

private lemma bound_nf {p : E[X]} (hp : p ≠ 0) {x : E} (hx : p.IsRoot x) :
    weilHeight x ≤ (∑ i ∈ p.support, weilHeight (p.coeff i)) + log 2 := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hx
  let c := p.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hp
  obtain ⟨a, ha⟩ : ∃ a, coords q a = c := by
    unfold c
    rw [hq, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]
    exact has_coord q _
  obtain ⟨b, hb⟩ : ∃ b, coords p b = c := has_coord p _
  have qne : coords q ≠ 0 := Function.ne_iff.mpr ⟨a, ha.trans_ne hc⟩
  have pne : coords p ≠ 0 := Function.ne_iff.mpr ⟨b, hb.trans_ne hc⟩
  apply (mul_le_mul_iff_right₀ (deg_pos E)).mp
  rw [degree_mul, mul_add, mul_sum]
  simp_rw [degree_mul]
  suffices logHeight (coords q) + logHeight₁ x ≤
      finrank ℚ E * log 2 + (logHeight (coords q) + logHeight (coords p)) by
    linarith [coords_le p]
  rw [logHeight₁_eq_logHeight, ← logHeight_fun_mul_eq qne pne,
    ← logHeight_fun_mul_eq qne (show ![x, 1] ≠ 0 by simp),
    ← logHeight_smul_eq_logHeight _ hc]
  apply difference_le
  · exact Function.ne_iff.mpr ⟨(a, b), mul_ne_zero (ha.trans_ne hc) (hb.trans_ne hc)⟩
  rintro ⟨i, t⟩
  fin_cases t
  · obtain ⟨j, k, e⟩ := recurrence hq i
    refine ⟨(j, b), (a, k), ?_⟩
    change c * (coords q i * x) = _
    rw [e, mul_sub, ha, hb, mul_comm c (coords q j)]
  · refine ⟨(i, b), (a, none), ?_⟩
    change c * (coords q i * 1) = coords q i * coords p b - coords q a * 0
    rw [hb, mul_zero, sub_zero, mul_one, mul_comm]

open IntermediateField

private lemma descends (p : K[X]) (hp : p ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (p.coeff i))
    {x : K} (hx : p.IsRoot x) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : E →+* K) (q : E[X]) (y : E),
      p = q.map f ∧ x = f y := by
  obtain ⟨M, _, hM⟩ := common_field _ p.coeffs.finite_toSet
    (by intro c hc; obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hc; exact ha i)
  have hm : p ∈ lifts (algebraMap M K) := by
    rw [lifts_iff_coeffs_subset_range]
    exact fun z hz => ⟨⟨z, hM hz⟩, rfl⟩
  rw [lifts_iff_set_range] at hm
  obtain ⟨q, rfl⟩ := hm
  have hm : IsAlgebraic M x := by
    refine ⟨q, fun e => hp (by rw [e, Polynomial.map_zero]), ?_⟩
    rwa [IsRoot, eval_map] at hx
  let S := adjoin M ({x} : Set K)
  have := adjoin.finiteDimensional hm.isIntegral
  refine ⟨S, inferInstance, NumberField.of_module_finite M S, algebraMap S K,
    q.map (algebraMap M S), AdjoinSimple.gen M x, ?_, rfl⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

lemma weilHeight_root_le
    (p : K[X]) (hp : p ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (p.coeff i))
    {x : K} (hx : p.IsRoot x) :
    IsAlgebraic ℚ x ∧ weilHeight x ≤ (∑ i ∈ p.support, weilHeight (p.coeff i)) + log 2 := by
  obtain ⟨E, _, _, f, q, y, rfl, rfl⟩ := descends p hp ha hx
  constructor
  · exact ((IsIntegral.of_finite ℚ y).map f.toRatAlgHom).isAlgebraic
  · rw [support_map_of_injective _ f.injective]
    simp_rw [coeff_map, weilHeight_map]
    exact bound_nf (fun e => hp (by rw [e, Polynomial.map_zero]))
      ((isRoot_map_iff f.injective).mp hx)

end OAI.ArithmeticGeometry.Langlands.HeightProof
