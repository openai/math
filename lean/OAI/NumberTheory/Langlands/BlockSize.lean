module

public import OAI.NumberTheory.Langlands.MGL.OpSize
public import OAI.NumberTheory.Langlands.Blocks.ParabolicDefs

/-!
# Operator norms and blocks
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open Matrix

variable {K : Type} [NontriviallyNormedField K] {m n : ℕ}

namespace MGL

lemma rowSize_comp_le (x : Fin n → K) {f : Fin m → Fin n} (hf : Function.Injective f) :
    rowSize (x ∘ f) ≤ rowSize x := by
  unfold rowSize
  split
  · apply Real.sqrt_le_sqrt
    let g (i) := ‖x i‖ ^ 2
    have e := Finset.sum_image (s := Finset.univ) (f := g) (hf.injOn)
    exact e.symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (f i)

lemma opSize_submatrix_le [LocalFld K] (A : Matrix (Fin n) (Fin n) K)
    {f g : Fin m → Fin n} (hf : Function.Injective f) (hg : Function.Injective g) :
    opSize (A.submatrix f g) ≤ opSize A := by
  let B := A.submatrix f id
  refine opSize_le _ (opSize_nonneg _) fun x => (rowSize_comp_le (x ᵥ* B) hg).trans ?_
  obtain ⟨y, hy, e⟩ := exists_rowSize_eq_norm_dotProduct (x ᵥ* B)
  rw [e, ← dotProduct_mulVec]
  refine (norm_dotProduct_le ..).trans (mul_le_mul_of_nonneg_left ?_ (rowSize_nonneg _))
  exact (rowSize_comp_le (A *ᵥ y) hf).trans ((rowSize_mulVec_le ..).trans
    (mul_le_of_le_one_right (opSize_nonneg _) hy))

end MGL

namespace Blocks
open MGL

variable {ι : Type} [LinearOrder ι] [Fintype ι] (s : Blocks n ι)

lemma rowSize_le_of_blocks (x y : Fin n → K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, rowSize (x ∘ s.coord i) ≤ c * rowSize (y ∘ s.coord i)) :
    rowSize x ≤ c * rowSize y := by
  by_cases ha : IsArch K
  · have e {m : ℕ} (z : Fin m → K) : rowSize z ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
      rw [rowSize, ite_eq_left ha, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have e' (z : Fin n → K) :
        rowSize z ^ 2 = ∑ i, rowSize (z ∘ s.coord i) ^ 2 := by
      simp only [e]
      exact s.sum_coord _
    apply le_of_sq_le_sq _ (mul_nonneg hc (rowSize_nonneg _))
    rw [e', mul_pow, e', Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (rowSize_nonneg _) (h i) _
  · rw [rowSize, ite_eq_right ha]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (rowSize_nonneg _))).mpr fun i => ?_
    obtain ⟨j, a, rfl⟩ := s.exists_coord i
    exact (norm_le_rowSize (x ∘ s.coord j) a).trans ((h j).trans
      (mul_le_mul_of_nonneg_left (rowSize_comp_le y (s.coord_injective j)) hc))

variable [LocalFld K]

lemma groupSize_proj_le (g : s.parabolic K) (i : ι) :
    groupSize (s.proj g i) ≤ groupSize g.val :=
  max_le_max le_rfl (max_le_max
    (opSize_submatrix_le _ (s.coord_injective i) (s.coord_injective i))
    (opSize_submatrix_le _ (s.coord_injective i) (s.coord_injective i)))

lemma groupSize_lowerProj_le (g : s.lower K) (i : ι) :
    groupSize (s.lowerProj g i) ≤ groupSize g.val := by
  rw [lowerProj_def, groupSize_contragredient]
  exact (s.groupSize_proj_le ..).trans (groupSize_contragredient _).le

private lemma opSize_block_le (d : ∀ i, MGL (s.size i) K)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, groupSize (d i) ≤ c) :
    opSize (s.block d).val ≤ c := by
  refine opSize_le _ hc fun x => ?_
  rw [mul_comm]
  refine s.rowSize_le_of_blocks _ _ hc fun i => ?_
  have e : (x ᵥ* (s.block d).val) ∘ s.coord i = (x ∘ s.coord i) ᵥ* (d i).val := by
    funext a
    simp only [Function.comp_apply, vecMul, dotProduct]
    rw [s.sum_coord, Finset.sum_eq_single i]
    · simp only [block_apply]
    · intro j _ hj; simp [block_apply_of_ne s d hj]
    · simp
  rw [e, mul_comm]
  exact (rowSize_vecMul_le ..).trans (mul_le_mul_of_nonneg_left
    ((opSize_le_groupSize _).trans (h i)) (rowSize_nonneg _))

lemma groupSize_block_le (d : ∀ i, MGL (s.size i) K)
    {c : ℝ} (hc : 1 ≤ c) (h : ∀ i, groupSize (d i) ≤ c) :
    groupSize (s.block d) ≤ c := by
  have hc' := zero_le_one.trans hc
  refine groupSize_le _ hc (opSize_block_le s d hc' h) ?_
  rw [← map_inv]
  exact opSize_block_le s _ hc' fun i => (groupSize_inv _).trans_le (h i)

lemma groupSize_block_le_prod (d : ∀ i, MGL (s.size i) K) :
    groupSize (s.block d) ≤ ∏ i, groupSize (d i) :=
  s.groupSize_block_le d (Finset.one_le_prod₀ fun _ _ => one_le_groupSize _) fun i => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (groupSize_pos _).le
      (Finset.one_le_prod₀ fun _ _ => one_le_groupSize _)

end Blocks
end OAI.NumberTheory.Langlands
