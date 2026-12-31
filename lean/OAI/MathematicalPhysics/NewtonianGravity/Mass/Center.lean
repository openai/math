module

public import OAI.MathematicalPhysics.NewtonianGravity.Core

/-!
# Centers of mass

Mass and center of mass of a set of particles: elementary properties, including the
contraction bound.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Finset

variable {ι : Type} (m : Mass ι) {d : ℕ} {s t : Finset ι}

@[simp] lemma weight_empty : m.weight ∅ = 0 := sum_empty

@[simp] lemma weight_singleton (i : ι) : m.weight {i} = m i := sum_singleton _ _

lemma weight_insert [DecidableEq ι] {i : ι} (h : i ∉ s) :
    m.weight (insert i s) = m i + m.weight s :=
  sum_insert h

lemma weight_pair [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    m.weight {i, j} = m i + m j :=
  sum_pair h

lemma weight_union [DecidableEq ι] (h : Disjoint s t) :
    m.weight (s ∪ t) = m.weight s + m.weight t :=
  sum_union h

@[simp] lemma center_empty : m.center (d := d) ∅ = 0 := by
  simp [center]

lemma center_congr {q q' : Config ι d} (h : ∀ i ∈ s, q i = q' i) :
    m.center s q = m.center s q' := by
  rw [center_apply, center_apply]
  exact congrArg _ (sum_congr rfl fun i hi => congrArg _ (h i hi))

lemma smul_center_of_ne_zero (h : m.weight s ≠ 0) (q : Config ι d) :
    m.weight s • m.center s q = ∑ i ∈ s, m i • q i := by
  rw [center_apply, smul_inv_smul₀ h]

lemma center_const_of_ne_zero (h : m.weight s ≠ 0) (x : V d) :
    m.center s (fun _ => x) = x := by
  rw [center_apply, ← sum_smul]
  exact inv_smul_smul₀ h x

lemma center_pair [DecidableEq ι] {i j : ι} (h : i ≠ j) (q : Config ι d) :
    m.center {i, j} q = (m i + m j)⁻¹ • (m i • q i + m j • q j) := by
  rw [center_apply, weight_pair m h, sum_pair h]

namespace Pos

variable {m} (hm : m.Pos)
include hm

lemma weight_pos (hs : s.Nonempty) : 0 < m.weight s :=
  sum_pos (fun i _ => hm i) hs

lemma total_pos [Fintype ι] [Nonempty ι] : 0 < m.total :=
  hm.weight_pos univ_nonempty

lemma weight_nonneg (s : Finset ι) : 0 ≤ m.weight s :=
  sum_nonneg (fun i _ => (hm i).le)

lemma weight_le_weight (h : s ⊆ t) : m.weight s ≤ m.weight t :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (hm i).le)

lemma weight_le_total [Fintype ι] (s : Finset ι) : m.weight s ≤ m.total :=
  hm.weight_le_weight (subset_univ s)

lemma le_weight {i : ι} (h : i ∈ s) : m i ≤ m.weight s :=
  single_le_sum (fun i _ => (hm i).le) h

lemma le_total [Fintype ι] (i : ι) : m i ≤ m.total :=
  hm.le_weight (mem_univ i)

lemma smul_center (s : Finset ι) (q : Config ι d) :
    m.weight s • m.center s q = ∑ i ∈ s, m i • q i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [weight_empty, zero_smul, sum_empty]
  exact m.smul_center_of_ne_zero (hm.weight_pos hs).ne' q

lemma center_const (hs : s.Nonempty) (x : V d) : m.center s (fun _ => x) = x :=
  m.center_const_of_ne_zero (hm.weight_pos hs).ne' x

lemma center_eq_of_const {q : Config ι d} {x : V d} (hs : s.Nonempty)
    (h : ∀ i ∈ s, q i = x) : m.center s q = x :=
  (m.center_congr h).trans (hm.center_const hs _)

lemma center_singleton (i : ι) (q : Config ι d) : m.center {i} q = q i :=
  hm.center_eq_of_const (singleton_nonempty i) fun _ hj => congrArg q (mem_singleton.mp hj)

lemma sum_rel (s : Finset ι) (q : Config ι d) :
    ∑ i ∈ s, m i • (q i - m.center s q) = 0 := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul]
  exact sub_eq_zero.mpr (hm.smul_center s q).symm

section

variable {q : Config ι d} {x : V d} {r : ℝ}

lemma norm_center_le (hs : s.Nonempty) (h : ∀ i ∈ s, ‖q i‖ ≤ r) :
    ‖m.center s q‖ ≤ r := by
  apply le_of_mul_le_mul_left _ (hm.weight_pos hs)
  rw [← Real.norm_of_nonneg (hm.weight_pos hs).le, ← norm_smul, hm.smul_center]
  apply (norm_sum_le _ _).trans
  rw [Real.norm_of_nonneg (hm.weight_pos hs).le, weight, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [norm_smul, Real.norm_of_nonneg (hm i).le]
  exact mul_le_mul_of_nonneg_left (h i hi) (hm i).le

lemma norm_center_sub_le (hs : s.Nonempty) (h : ∀ i ∈ s, ‖q i - x‖ ≤ r) :
    ‖m.center s q - x‖ ≤ r := by
  rw [← hm.center_const hs x, ← map_sub]
  exact hm.norm_center_le hs h

lemma norm_sub_center_le (hs : s.Nonempty) (h : ∀ i ∈ s, ‖x - q i‖ ≤ r) :
    ‖x - m.center s q‖ ≤ r := by
  rw [← hm.center_const hs x, ← map_sub]
  exact hm.norm_center_le hs h

lemma norm_center_sub_center_le {q' : Config ι d}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : ∀ i ∈ s, ∀ j ∈ t, ‖q i - q' j‖ ≤ r) :
    ‖m.center s q - m.center t q'‖ ≤ r :=
  hm.norm_center_sub_le hs fun i hi => hm.norm_sub_center_le ht (h i hi)

end

lemma norm_center_le_norm [Fintype ι] (s : Finset ι) (q : Config ι d) :
    ‖m.center s q‖ ≤ ‖q‖ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [center_empty, zero_apply, norm_zero]
    exact norm_nonneg _
  exact hm.norm_center_le hs fun i _ => norm_le_pi_norm q i

lemma opNorm_center_le [Fintype ι] (s : Finset ι) : ‖m.center (d := d) s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q =>
    (hm.norm_center_le_norm s q).trans_eq (one_mul _).symm

end Pos
end OAI.MathematicalPhysics.NewtonianGravity.Mass
