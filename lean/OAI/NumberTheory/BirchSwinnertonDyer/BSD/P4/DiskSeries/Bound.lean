module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeriesBasic
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multiplicative majorants on a disk

For a stable finite-order computation we need only the size through degree `n`.
This file unifies the two cases:
* at archimedean places, the sum of norms (weighted by powers of radius)
* at nonarchimedean places, the max
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped PowerSeries
open Finset

namespace BSD.P4.DiskSeries

variable {K : Type*} [NormedField K]

open Classical in
/-- Size through degree `n` (inclusive) at radius `r` (clipped to nonnegative). -/
def size (f : K⟦X⟧) (r : ℝ) (n : ℕ) : ℝ :=
  if IsUltrametricDist K then
    (range (n + 1)).sup' (by simp) (fun i => ‖f.coeff i‖ * max 0 r ^ i)
  else ∑ i ∈ range (n + 1), ‖f.coeff i‖ * max 0 r ^ i

/-- A (submultiplicative) bound at the disk radius. -/
def Bound (f : K⟦X⟧) (r C : ℝ) : Prop := ∀ n, size f r n ≤ C

section size

variable {r s A : ℝ} {i n m : ℕ}

theorem size_arch (hu : ¬ IsUltrametricDist K) (f : K⟦X⟧) (r : ℝ) (n : ℕ) :
    size f r n = ∑ i ∈ range (n+1), ‖f.coeff i‖ * max 0 r ^ i := by
  simp [size, hu]

theorem size_le_nonarch_iff [hu : IsUltrametricDist K] (f : K⟦X⟧) :
    size f r n ≤ A ↔ ∀ i ≤ n, ‖f.coeff i‖ * max 0 r ^ i ≤ A := by
  simp [size, hu, sup'_le_iff]

theorem le_size (f : K⟦X⟧) (r : ℝ) (hi : i ≤ n) :
    ‖f.coeff i‖ * max 0 r ^ i ≤ size f r n := by
  by_cases h : IsUltrametricDist K
  · exact (size_le_nonarch_iff f).mp le_rfl i hi
  rw [size_arch h]
  exact single_le_sum (f := fun i => ‖f.coeff i‖ * max 0 r ^ i)
    (fun _ _ => by positivity) (mem_range.mpr (by omega))

theorem size_nonneg (f : K⟦X⟧) (r : ℝ) (n : ℕ) : 0 ≤ size f r n :=
  (le_size f r (Nat.zero_le n)).trans' (by positivity)

theorem size_le_sum (f : K⟦X⟧) (r : ℝ) (n : ℕ) :
    size f r n ≤ ∑ i ∈ range (n+1), ‖f.coeff i‖ * max 0 r ^ i := by
  by_cases h : IsUltrametricDist K
  · rw [size_le_nonarch_iff]
    intro i hi
    exact single_le_sum (f := fun i => ‖f.coeff i‖ * max 0 r ^ i)
      (fun _ _ => by positivity) (mem_range.mpr (by omega))
  exact (size_arch h ..).le

theorem size_le_smul {f g : K⟦X⟧} (hm : n ≤ m) (hA : 0 ≤ A)
    (h : ∀ i ≤ n, ‖f.coeff i‖ * max 0 r ^ i ≤ A * (‖g.coeff i‖ * max 0 s ^ i)) :
    size f r n ≤ A * size g s m := by
  by_cases hu : IsUltrametricDist K
  · rw [size_le_nonarch_iff]
    exact fun i hi => (h i hi).trans (mul_le_mul_of_nonneg_left (le_size g s (hi.trans hm)) hA)
  rw [size_arch hu g, mul_sum]
  apply (size_le_sum f r n).trans
  exact sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ hm)) (fun _ _ _ => by positivity)
    |>.trans' (sum_le_sum fun i hi => h i (Nat.lt_succ_iff.mp (mem_range.mp hi)))

@[gcongr]
theorem size_mono (f : K⟦X⟧) (hr : r ≤ s) (hm : n ≤ m) :
    size f r n ≤ size f s m := by
  rw [← one_mul (size f s m)]
  apply size_le_smul hm (by norm_num)
  intro i _
  rw [one_mul]
  gcongr

theorem size_congr {f g : K⟦X⟧} (h : ∀ i ≤ n, f.coeff i = g.coeff i) :
    size f r n = size g r n := by
  unfold size
  split
  · exact sup'_congr _ rfl fun i hi => by rw [h i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  exact sum_congr rfl fun i hi => by rw [h i (Nat.lt_succ_iff.mp (mem_range.mp hi))]

@[simp] theorem size_neg (f : K⟦X⟧) (r : ℝ) (n : ℕ) : size (-f) r n = size f r n := by
  simp [size]

@[simp] theorem size_C (a : K) (r : ℝ) (n : ℕ) : size (PowerSeries.C a) r n = ‖a‖ := by
  apply le_antisymm
  · apply (size_le_sum _ r n).trans
    simp [PowerSeries.coeff_C, apply_ite]
  simpa using le_size (PowerSeries.C a) r (Nat.zero_le n)

@[simp] theorem size_zero (r : ℝ) (n : ℕ) : size (0 : K⟦X⟧) r n = 0 := by
  simpa using size_C (0 : K) r n

@[simp] theorem size_one (r : ℝ) (n : ℕ) : size (1 : K⟦X⟧) r n = 1 := by
  simpa using size_C (1 : K) r n

theorem size_X_le (hr : 0 ≤ r) (n : ℕ) : size (PowerSeries.X : K⟦X⟧) r n ≤ r := by
  apply (size_le_sum _ r n).trans
  simp [PowerSeries.coeff_X, apply_ite, hr]
  split <;> simp [hr]

variable (f g : K⟦X⟧) (r : ℝ) (n : ℕ)

theorem size_add_le_max [IsUltrametricDist K] :
    size (f+g) r n ≤ max (size f r n) (size g r n) := by
  rw [size_le_nonarch_iff]
  intro i hi
  rw [map_add]
  rcases le_max_iff.mp (IsUltrametricDist.norm_add_le_max (f.coeff i) (g.coeff i)) with h|h
  · exact le_max_of_le_left ((mul_le_mul_of_nonneg_right h (by positivity)).trans (le_size f r hi))
  exact le_max_of_le_right ((mul_le_mul_of_nonneg_right h (by positivity)).trans (le_size g r hi))

theorem size_add_le : size (f+g) r n ≤ size f r n + size g r n := by
  by_cases h : IsUltrametricDist K
  · exact (size_add_le_max ..).trans (max_le (le_add_of_nonneg_right (size_nonneg ..))
      (le_add_of_nonneg_left (size_nonneg ..)))
  simp only [size_arch h, map_add, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity)

theorem size_mul_le : size (f*g) r n ≤ size f r n * size g r n := by
  by_cases h : IsUltrametricDist K
  · rw [size_le_nonarch_iff]
    intro i hi
    obtain ⟨p,hp,h'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (show (antidiagonal i).Nonempty from ⟨(0,i),by simp⟩)
      (fun p => f.coeff p.1 * g.coeff p.2)
    rw [PowerSeries.coeff_mul]
    apply (mul_le_mul_of_nonneg_right h' (by positivity)).trans
    rw [mem_antidiagonal] at hp
    rw [norm_mul, ← hp, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (le_size _ _ (by omega)) (le_size _ _ (by omega)) (by positivity)
      (size_nonneg ..)
  simp only [size_arch h]
  apply (sum_le_sum fun i hi => norm_coeff_mul_mul_pow_le f g (le_max_left (0:ℝ) r) i).trans
  rw [← sum_biUnion, sum_mul_sum]
  · rw [← sum_product']
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
      rw [mem_range] at hi
      rw [mem_antidiagonal] at hp
      simp only [mem_product, mem_range]; omega
    intro p _ _
    positivity
  intro i _ j _ h
  exact disjoint_left.mpr (fun _ h₁ h₂ => h ((mem_antidiagonal.mp h₁).symm.trans (mem_antidiagonal.mp h₂)))

end size

variable {f g : K⟦X⟧} {r s A B : ℝ}

theorem bound_C (a : K) (r : ℝ) : Bound (PowerSeries.C a) r ‖a‖ :=
  fun _ => (size_C ..).le

theorem bound_algebraMap (a : K) (r : ℝ) :
    Bound (algebraMap K K⟦X⟧ a) r ‖a‖ := by
  rw [PowerSeries.algebraMap_eq]
  exact bound_C a r

theorem bound_X (hr : 0 ≤ r) : Bound (PowerSeries.X : K⟦X⟧) r r := size_X_le hr

theorem bound_zero : Bound (0 : K⟦X⟧) r 0 := fun _ => (size_zero ..).le

theorem bound_one : Bound (1 : K⟦X⟧) r 1 := fun _ => (size_one ..).le

namespace Bound

theorem of_le (h : Bound f r A) (h' : A ≤ B) : Bound f r B :=
  fun n => (h n).trans h'

theorem mono (h : Bound f r A) (hs : s ≤ r) : Bound f s A :=
  fun n => (size_mono f hs le_rfl).trans (h n)

theorem nonneg (h : Bound f r A) : 0 ≤ A := (size_nonneg ..).trans (h 0)

theorem neg (h : Bound f r A) : Bound (-f) r A :=
  fun n => by rw [size_neg]; exact h n

theorem add (hf : Bound f r A) (hg : Bound g r B) : Bound (f+g) r (A+B) :=
  fun n => (size_add_le ..).trans (add_le_add (hf n) (hg n))

theorem sub (hf : Bound f r A) (hg : Bound g r B) : Bound (f-g) r (A+B) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem ultra_add [IsUltrametricDist K] (hf : Bound f r A) (hg : Bound g r A) :
    Bound (f+g) r A :=
  fun n => (size_add_le_max ..).trans (max_le (hf n) (hg n))

theorem ultra_sub [IsUltrametricDist K] (hf : Bound f r A) (hg : Bound g r A) :
    Bound (f-g) r A := by
  rw [sub_eq_add_neg]
  exact hf.ultra_add hg.neg

theorem mul (hf : Bound f r A) (hg : Bound g r B) :
    Bound (f*g) r (A*B) :=
  fun n => (size_mul_le ..).trans (mul_le_mul (hf n) (hg n) (size_nonneg ..) hf.nonneg)

theorem pow (hf : Bound f r A) (n : ℕ) : Bound (f^n) r (A^n) := by
  induction n with
  | zero => simpa using (bound_one (K := K) (r := r))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem norm_coeff_le_mul (h : Bound f r A) (hr : 0 ≤ r) (i : ℕ) :
    ‖f.coeff i‖ * r ^ i ≤ A := by
  simpa only [max_eq_right hr] using (le_size f r le_rfl).trans (h i)

end Bound

theorem converges_of_sparse_bound
    (h : ∀ t : ℝ, 0 ≤ t → t < r → ∃ C, ∀ i, ‖f.coeff i‖ * t ^ i ≤ C) :
    Converges f r := by
  intro t ht ht'
  obtain ⟨s, hs, hs'⟩ := exists_between ht'
  have hsp : 0 < s := ht.trans_lt hs
  obtain ⟨C,hC⟩ := h s hsp.le hs'
  refine ((summable_geometric_of_lt_one (div_nonneg ht hsp.le)
    ((div_lt_one hsp).mpr hs)).mul_left C).of_nonneg_of_le (by intros; positivity) ?_
  intro i
  have := mul_le_mul_of_nonneg_right (hC i) (pow_nonneg (div_nonneg ht hsp.le) i)
  rwa [mul_assoc, ← mul_pow, mul_div_cancel₀ t hsp.ne'] at this

theorem Bound.converges (h : Bound f r A) : Converges f r :=
  converges_of_sparse_bound fun _ ht ht' => ⟨A, (h.mono ht'.le).norm_coeff_le_mul ht⟩

theorem Converges.exists_bound (h : Converges f r) (hs : 0 ≤ s) (hs' : s < r) :
    ∃ C, Bound f s C :=
  ⟨_, fun n => (size_le_sum f s n).trans (by
    simp only [max_eq_right hs]
    exact (h hs hs').sum_le_tsum _ (by intros; positivity))⟩

theorem Bound.norm_eval_le [CompleteSpace K] {d : DiskSeries K r}
    (h : Bound d.val s A) {z : K} (hz : ‖z‖ < r) (hz' : ‖z‖ ≤ s) :
    ‖eval z hz d‖ ≤ A := by
  have hz0 := norm_nonneg z
  by_cases hu : IsUltrametricDist K
  · rw [eval_apply]
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro i
    rw [norm_mul, norm_pow]
    exact (h.mono hz').norm_coeff_le_mul hz0 i
  apply le_of_tendsto' (d.hasSum_eval z hz).tendsto_sum_nat.norm
  intro n
  rcases n with _ | n
  · simpa using h.nonneg
  apply (norm_sum_le ..).trans
  simpa only [norm_mul, norm_pow, size_arch hu, max_eq_right hz0] using (h.mono hz') n

theorem Bound.smul_radius_pow (h : Bound f r A) (hr : 0 ≤ r) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) {m : ℕ} (hm : ∀ i < m, f.coeff i = 0) :
    Bound f (u*r) (u^m * A) := by
  intro n
  apply le_trans ?_ (mul_le_mul_of_nonneg_left (h n) (pow_nonneg hu _))
  apply size_le_smul le_rfl (pow_nonneg hu _)
  intro i _
  rcases lt_or_ge i m with hi|hi
  · simp [hm i hi]
  rw [max_eq_right (by positivity), max_eq_right hr, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu hu' hi) (by positivity)

variable {ι : Type*} {I : Finset ι} {x : ι → K⟦X⟧} {a : ι → ℝ}

theorem bound_sum (h : ∀ i ∈ I, Bound (x i) r (a i)) :
    Bound (∑ i ∈ I, x i) r (∑ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (bound_zero (K := K) (r := r))
  | @insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem bound_ultra_sum [IsUltrametricDist K] (hA : 0 ≤ A) (h : ∀ i ∈ I, Bound (x i) r A) :
    Bound (∑ i ∈ I, x i) r A := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact bound_zero.of_le hA
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).ultra_add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem bound_prod (h : ∀ i ∈ I, Bound (x i) r (a i)) :
    Bound (∏ i ∈ I, x i) r (∏ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (bound_one (K := K) (r := r))
  | @insert i I hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end BSD.P4.DiskSeries

end OAI.NumberTheory.BirchSwinnertonDyer
