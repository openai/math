module

public import OAI.AlgebraicGeometry.Langlands.Stability.Cartesian
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform relative approximation and density. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Filter Topology

variable {K L : Type} [Field K] [NormedField L] [Algebra K L]

def Fits (A : IntermediateField K L) (r : ℝ) (x : L) : Prop :=
  ∃ y ∈ A, ‖x - y‖ ≤ r * ‖x‖

variable {A : IntermediateField K L} {r : ℝ} {x y : L}

lemma fits_mem (hr : 0 ≤ r) (hx : x ∈ A) : Fits A r x :=
  ⟨x, hx, by simpa using mul_nonneg hr (norm_nonneg x)⟩

lemma fits_zero : Fits A r 0 :=
  ⟨0, A.zero_mem, by simp⟩

lemma Fits.dense (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h : ∀ x, Fits A r x) :
    Dense (A : Set L) := by
  intro x
  have app (n : ℕ) : Fits A (r^n) x := by
    induction n with
    | zero => exact ⟨0, A.zero_mem, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, hm⟩ := ih
      obtain ⟨z, hz, he⟩ := h (x - y)
      refine ⟨y + z, A.add_mem hy hz, ?_⟩
      rw [← sub_sub, pow_succ', mul_assoc]
      exact he.trans (mul_le_mul_of_nonneg_left hm hr.1.le)
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).mul_const ‖x‖
  rw [zero_mul] at tend
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (tend.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y, hy, hm⟩ := app n
  exact ⟨y, hy, by rw [dist_eq_norm]; exact hm.trans_lt hn⟩

variable [IsUltrametricDist L]

lemma Fits.add (hr : 0 ≤ r) (hx : Fits A r x) (hy : Fits A r y)
    (a : ‖x‖ ≤ ‖x + y‖) (b : ‖y‖ ≤ ‖x + y‖) : Fits A r (x + y) := by
  obtain ⟨u, hu, he⟩ := hx
  obtain ⟨v, hv, he'⟩ := hy
  refine ⟨u+v, A.add_mem hu hv, ?_⟩
  rw [add_sub_add_comm]
  exact nadd (he.trans <| mul_le_mul_of_nonneg_left a hr)
    (he'.trans <| mul_le_mul_of_nonneg_left b hr)

lemma Fits.sum {ι : Type*} {s : Finset ι} {x : ι → L} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, Fits A r (x i)) (hb : ∀ i ∈ s, ‖x i‖ ≤ ‖∑ j ∈ s, x j‖) :
    Fits A r (∑ j ∈ s, x j) := by
  unfold Fits at h
  choose! y hy he using h
  refine ⟨_, sum_mem hy, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact nsum_le (mul_nonneg hr (norm_nonneg _)) fun i hi ↦
    (he i hi).trans (mul_le_mul_of_nonneg_left (hb i hi) hr)

namespace Fits

variable (hr : r ∈ Set.Ioo (0 : ℝ) 1)
include hr

private lemma norm_eq (hx : x ≠ 0) (he : ‖x - y‖ ≤ r * ‖x‖) : ‖y‖ = ‖x‖ :=
  nclose (he.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hr.2))

lemma mul (hx : Fits A r x) (hy : Fits A r y) : Fits A r (x * y) := by
  by_cases hz : x = 0
  · simpa [hz] using (fits_zero (A := A) (r := r))
  obtain ⟨u, hu, he⟩ := hx
  obtain ⟨v, hv, he'⟩ := hy
  refine ⟨u*v, A.mul_mem hu hv, ntri (y := u*y) ?_ ?_⟩
  · rw [← sub_mul, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  · rw [← mul_sub, norm_mul, norm_mul, norm_eq hr hz he, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left he' (norm_nonneg _)

lemma inv (hx : Fits A r x) : Fits A r x⁻¹ := by
  by_cases hz : x = 0
  · simpa [hz] using (fits_zero (A := A) (r := r))
  obtain ⟨u, hu, he⟩ := hx
  have hn := norm_eq hr hz he
  have hu0 := norm_pos_iff.mp (show 0 < ‖u‖ by rw [hn]; exact norm_pos_iff.mpr hz)
  refine ⟨u⁻¹, A.inv_mem hu, ?_⟩
  rw [inv_sub_inv hz hu0, norm_div, norm_sub_rev, norm_mul, hn, norm_inv]
  have hp := norm_pos_iff.mpr hz
  rwa [div_le_iff₀ (mul_pos hp hp), mul_assoc, inv_mul_cancel_left₀ hp.ne']

lemma pow (hx : Fits A r x) (n : ℕ) : Fits A r (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact fits_mem hr.1.le A.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul hr hx

lemma zpow (hx : Fits A r x) (n : ℤ) : Fits A r (x ^ n) := by
  cases n with
  | ofNat n => simpa using hx.pow hr n
  | negSucc n => rw [zpow_negSucc]; exact (hx.pow hr _).inv hr

lemma prod {ι : Type*} {s : Finset ι} {x : ι → L}
    (h : ∀ i ∈ s, Fits A r (x i)) : Fits A r (∏ i ∈ s, x i) :=
  Finset.prod_induction _ _ (fun _ _ ↦ mul hr) (fits_mem hr.1.le A.one_mem) h

lemma smul (hx : Fits A r x) (c : K) : Fits A r (c • x) := by
  rw [Algebra.smul_def]
  exact (fits_mem hr.1.le (A.algebraMap_mem _)).mul hr hx

lemma closure {s : Set L} (h : ∀ y ∈ s, Fits A r y) (hx : x ∈ closure s) :
    Fits A r x := by
  by_cases hz : x = 0
  · rw [hz]; exact fits_zero
  have hp := mul_pos hr.1 (norm_pos_iff.mpr hz)
  obtain ⟨y, hy, he⟩ := Metric.mem_closure_iff.mp hx _ hp
  rw [dist_eq_norm] at he
  obtain ⟨u, hu, hm⟩ := h y hy
  rw [norm_eq hr hz he.le] at hm
  exact ⟨u, hu, ntri he.le hm⟩

end Fits

lemma eventually_tol : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT zero_lt_one

/-- Hits all leading terms. -/
def Hits (A : IntermediateField K L) : Prop :=
  ∀ x : L, x ≠ 0 → ∃ y ∈ A, ‖x - y‖ < ‖x‖

omit [IsUltrametricDist L] in
lemma Hits.fits (h : Hits A) (x : L) : ∀ᶠ r in 𝓝[<] (1 : ℝ), Fits A r x := by
  by_cases hx : x = 0
  · rw [hx]; exact Eventually.of_forall fun _ ↦ fits_zero
  obtain ⟨y, hy, e⟩ := h x hx
  have hp := norm_pos_iff.mpr hx
  filter_upwards [Ioo_mem_nhdsLT ((div_lt_one hp).mpr e)] with r hr
  exact ⟨y, hy, (div_le_iff₀ hp).mp hr.1.le⟩

variable {F : Type} [NormedField F] [NormedAlgebra F L]

lemma Fits.of_dense (hr : r ∈ Set.Ioo (0 : ℝ) 1) {s : Set F} (hd : Dense s)
    (h : ∀ y ∈ s, Fits A r (algebraMap F L y)) (z : F) : Fits A r (algebraMap F L z) := by
  refine Fits.closure hr ?_
    (mem_closure_image (algebraMap_isometry F L).continuous.continuousAt (hd z))
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

lemma Hits.dense [FiniteDimensional F L] (h : Hits A) (hc : Cartesian F L)
    (he : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ y : F, Fits A r (algebraMap F L y)) :
    Dense (A : Set L) := by
  obtain ⟨b, hb⟩ := hc.basis
  have hf : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ i, Fits A r (b i) :=
    eventually_all.mpr fun i ↦ h.fits (b i)
  obtain ⟨r, hr, hf', he'⟩ := (eventually_tol.and (hf.and he)).exists
  apply Fits.dense hr
  intro z
  rw [← b.sum_repr z]
  refine Fits.sum hr.1.le (fun i _ ↦ ?_) (fun i _ ↦ hb.2 (b.repr z) i)
  rw [Algebra.smul_def]
  exact (he' _).mul hr (hf' i)

variable {S : Subalgebra K L}

lemma inverse_mem_closure (hx : x ∈ S) (hy : y⁻¹ ∈ S) (he : ‖x - y‖ < ‖x‖) :
    x⁻¹ ∈ S.topologicalClosure := by
  have p := (norm_nonneg _).trans_lt he
  have hx0 := norm_pos_iff.mp p
  have hy0 := norm_pos_iff.mp (show 0 < ‖y‖ by rwa [nclose he])
  let z := 1 - x * y⁻¹
  have hz : z ∈ S := S.sub_mem S.one_mem (S.mul_mem hx hy)
  have hlt : ‖z‖ < 1 := by
    unfold z
    rw [← div_eq_mul_inv, one_sub_div hy0, norm_div, nclose he, div_lt_one p, norm_sub_rev]
    exact he
  have tend : Tendsto (fun n : ℕ ↦ z ^ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hlt
  have lim := (tend.const_sub 1).mul_const x⁻¹
  rw [sub_zero, one_mul] at lim
  refine mem_closure_of_tendsto (s := (S : Set L)) lim (Eventually.of_forall fun n ↦ ?_)
  have e : (1 - z) * x⁻¹ = y⁻¹ := by
    rw [show 1 - z = x * y⁻¹ by simp [z], mul_right_comm, mul_inv_cancel₀ hx0, one_mul]
  rw [← geom_sum_mul_neg, mul_assoc, e]
  exact S.mul_mem (sum_mem fun i _ ↦ pow_mem hz i) hy

lemma dense_subalgebra {s : Set L} (hd : Dense (adjoin K s : Set L)) (hs : s ⊆ S)
    (h : ∀ x ∈ S, x ≠ 0 → ∃ y, y⁻¹ ∈ S ∧ ‖x - y‖ < ‖x‖) :
    Dense (S : Set L) := by
  have le : Algebra.adjoin K s ≤ S := Algebra.adjoin_le hs
  intro z
  refine closure_minimal ?_ isClosed_closure (hd z)
  intro a ha
  obtain ⟨b, hb, x, hx, rfl⟩ := mem_adjoin_iff_div.mp ha
  rw [div_eq_mul_inv]
  apply S.topologicalClosure.mul_mem (S.le_topologicalClosure (le hb))
  by_cases he : x = 0
  · rw [he, inv_zero]
    exact zero_mem _
  obtain ⟨y, hy, hh⟩ := h x (le hx) he
  exact inverse_mem_closure (le hx) hy hh

end OAI.AlgebraicGeometry.Langlands.Stability
