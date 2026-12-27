module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ULog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp

/-!
# Logarithm on local fields

The unit norm group and small balls.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common

variable (p : Nat.Primes) {K : Type*} [NormedField K]
  [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

lemma isLogUnit_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsLogUnit (f i)) :
    IsLogUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (isLogUnit_one (R := K))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [CompleteSpace K]

lemma ulog_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsLogUnit (f i)) :
    ulog p (∏ i ∈ s, f i) = ∑ i ∈ s, ulog p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ulog_one]
  | insert i s hi ih =>
    have hs := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      ulog_mul p (h i (by simp)) (isLogUnit_prod s f hs), ih hs]

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma ulog_algebraMap {x : ℚ_[p]} (hx : IsLogUnit x) :
    ulog p (algebraMap ℚ_[p] K x) = algebraMap _ _ (ulog p x) :=
  (map_ulog p (Algebra.ofId _ _) (continuous_algebraMap ..) hx).symm

variable [FiniteDimensional ℚ_[p] K]

open Hodge in
lemma IsLogUnit.norm {x : K} (hx : IsLogUnit x) : IsLogUnit (Algebra.norm ℚ_[p] x) := by
  have h : IsLogUnit (algebraMap _ (Cp p) (Algebra.norm ℚ_[p] x)) := by
    rw [Algebra.norm_eq_prod_embeddings]
    exact isLogUnit_prod _ _ fun σ _ =>
      isLogUnit_map p σ σ.toLinearMap.continuous_of_finiteDimensional hx
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm, by rwa [← norm_algebraMap' (Cp p), map_sub, map_pow, map_one]⟩

open Hodge in
lemma IsLogUnit.ulog_norm {x : K} (hx : IsLogUnit x) :
    ulog p (Algebra.norm ℚ_[p] x) = Algebra.trace ℚ_[p] K (ulog p x) := by
  apply (algebraMap _ (Cp p)).injective
  rw [trace_eq_sum_embeddings, ← ulog_algebraMap p (hx.norm p), Algebra.norm_eq_prod_embeddings,
    ulog_prod]
  · exact Finset.sum_congr rfl fun σ _ =>
      (map_ulog p σ σ.toLinearMap.continuous_of_finiteDimensional hx).symm
  · exact fun σ _ => isLogUnit_map p σ σ.toLinearMap.continuous_of_finiteDimensional hx

end BSD.Common

namespace BSD.Common

variable (p : Nat.Primes) {K : Type*} [NontriviallyNormedField K]
  [LocalFld K] [NormedAlgebra ℚ_[p] K]

lemma ulog_norm_eq_trace [FiniteDimensional ℚ_[p] K] {x : K} (hx : ‖x‖ = 1) :
    ulog p (Algebra.norm ℚ_[p] x) = Algebra.trace ℚ_[p] K (ulog p x) :=
  (isLogUnit_of_norm_one hx).ulog_norm p

private lemma near {x : K} (hx : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  simpa [max_eq_right hx.le] using
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (show ‖x-1‖ ≠ ‖(1 : K)‖ by
      rw [norm_one]; exact hx.ne)

lemma ulog_isometry {x y : K} (hx : ‖x-1‖ < 1/2) (hy : ‖y-1‖ < 1/2) :
    ‖ulog p x - ulog p y‖ = ‖x-y‖ := by
  have hy' := near (hy.trans (by norm_num))
  have hyn := norm_ne_zero_iff.mp (ne_zero_of_eq_one hy')
  have e : ‖x/y-1‖ = ‖x-y‖ := by rw [div_sub_one hyn, norm_div, hy', div_one]
  have h : ‖x/y-1‖ < 1/2 := by
    rw [e, ← sub_sub_sub_cancel_right x y 1]
    rw [sub_eq_add_neg (x-1)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx (by rwa [norm_neg]))
  rw [← e, ← ulog_norm p h]
  congr 1
  rw [sub_eq_iff_eq_add]
  rw [← ulog_mul p (isLogUnit_of_near (h.trans (by norm_num)))
    (isLogUnit_of_norm_one hy'), div_mul_cancel₀ _ hyn]

lemma exists_ulog {a : K} (ha : ‖a‖ < 1/2) :
    ∃ x : K, ‖x-1‖ = ‖a‖ ∧ ulog p x = a := by
  let B := Metric.closedBall (1 : K) ‖a‖
  have mem x : x ∈ B ↔ ‖x-1‖ ≤ ‖a‖ := by rw [Metric.mem_closedBall, dist_eq_norm]
  have neu : (1 : K) ∈ B := by rw [mem]; simp
  have near' x (hx : x ∈ B) := ((mem x).mp hx).trans_lt ha
  have near'' x hx := (near' x hx).trans (by norm_num : (1:ℝ)/2 < 1)
  have u x hx := isLogUnit_of_near (near'' x hx)
  obtain ⟨x,hx,h⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_, neu⟩
    (f := fun x => ‖a - ulog p x‖) (fun x hx =>
      (continuousAt_const.sub ((u x hx).continuousAt_ulog p)).norm.continuousWithinAt)
  let d := a - ulog p x
  have hd : ‖d‖ ≤ ‖a‖ := by simpa [ulog_one] using h neu
  have ht : d + 1 ∈ B := by rwa [mem, add_sub_cancel_right]
  have hm : x * (d + 1) ∈ B := by
    rw [mem, mul_add_one, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by
      rwa [norm_mul, near (near'' x hx), one_mul]) ((mem _).mp hx))
  have hle : ‖d‖ ≤ 2 * ‖d‖^2 := by
    apply (h hm).trans
    change ‖a - ulog p (x * (d + 1))‖ ≤ _
    rw [ulog_mul p (u _ hx) (u _ ht), ← sub_sub, norm_sub_rev]
    simpa only [add_sub_cancel_right] using ulog_error p (near' _ ht).le
  have hzero : ‖d‖ = 0 := by
    by_contra hne
    exact not_lt_of_ge hle (by
      rw [sq, ← mul_assoc]
      exact mul_lt_of_lt_one_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) (by linarith))
  have he := (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  exact ⟨x, by rw [← ulog_norm p (near' _ hx), he], he⟩

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
