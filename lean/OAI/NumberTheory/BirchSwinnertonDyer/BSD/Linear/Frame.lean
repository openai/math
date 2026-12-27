module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear.Contract
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear.Pivot
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite frame and entrywise descent

Normalization used when admitting high-dimensional unit-vector
witnesses for inclusion of Laurent kernels in the polynomial model.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear

open Module

variable {K L ι : Type*} [NormedField K] [NormedField L]

namespace Pivot

variable [Fintype ι] {U : Submodule K (ι → K)} (p : Pivot U)

def proj : Matrix ι ι K := p.cols * p.pick

lemma proj_mem (x) : p.proj.mulVec x ∈ U := by
  rw [proj, ← Matrix.mulVec_mulVec]
  exact p.cols_mulVec_mem _

lemma proj_fixed {x} (hx : x ∈ U) : p.proj.mulVec x = x := by
  rw [proj, ← Matrix.mulVec_mulVec, pick_mulVec]
  exact p.cols_mulVec_pick _ hx

omit [Fintype ι]

lemma proj_key (i j) : p.proj i (p.key j) = (p.basis j).1 i := by
  classical
  simp [proj, Matrix.mul_apply, cols, pick, p.key_injective.eq_iff]

lemma proj_nokey (i j) (hj : j ∉ Set.range p.key) : p.proj i j = 0 := by
  classical
  simp [proj, Matrix.mul_apply, pick, show ∀ k, p.key k ≠ j by simpa using hj]

lemma proj_norm (i j) : ‖p.proj i j‖ ≤ 1 := by
  by_cases hj : j ∈ Set.range p.key
  · obtain ⟨j,rfl⟩ := hj
    rw [proj_key]
    exact p.norm_le _ _
  · simp [proj_nokey _ _ _ hj]

end Pivot

namespace Retraction

variable {κ : Type*} {e : K →+* L} (r : Retraction e)

def res (σ : ι → κ) : (κ → L) →+ (ι → K) where
  toFun x := fun i => r.r (x (σ i))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_zero' := funext fun _ => map_zero _

lemma norm_res [Fintype ι] [Fintype κ] (σ : ι → κ) (x) : ‖r.res σ x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
    (r.norm_le _).trans (norm_le_pi_norm x (σ i))

lemma mulVec_res_apply [Fintype ι] {j : Type*} (σ : ι → κ) (A : Matrix j ι K) (x) (z) :
    A.mulVec (r.res σ x) z = r.r ((A.map e).mulVec (x ∘ σ) z) := by
  simp [Matrix.mulVec, dotProduct, res, r_mul]

lemma exists_frame [Fintype ι] [Fintype κ] (U : Submodule L (κ → L)) (σ : ι ≃ κ) :
    ∃ X : Matrix ι ι K, X * X = X ∧
      finrank L U ≤ X.rank ∧
      (∀ i j, ‖X i j‖ ≤ 1) ∧
      (∀ j, ∃ x ∈ U, ‖x‖ ≤ 1 ∧ X.col j = r.res σ x) := by
  classical
  let p := pivot U
  let X : Matrix ι ι K := (p.proj.map r.r).submatrix σ σ
  let f := σ.symm ∘ p.key
  have hf i j : X (f i) (f j) = if i = j then 1 else 0 := by
    simp [X, f, Pivot.proj_key, Pivot.basis_key, apply_ite r.r, r_one]
  have hn i j (hj : j ∉ Set.range f) : X i j = 0 := by
    have : σ j ∉ Set.range p.key := by
      rintro ⟨k,h⟩
      exact hj ⟨k, by simp [f,h]⟩
    simp [X, p.proj_nokey _ _ this]
  refine ⟨X, ?_, ?_, fun i j => (r.norm_le _).trans (p.proj_norm _ _), ?_⟩
  · ext i j; rw [Matrix.mul_apply]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hj
      rw [Finset.sum_eq_single_of_mem (f j) (Finset.mem_univ _), hf, _root_.ite_eq_left rfl, mul_one]
      intro k _ hk
      by_cases hm : k ∈ Set.range f
      · obtain ⟨k,rfl⟩ := hm
        rw [hf, _root_.ite_eq_right (mt (congrArg f) hk), mul_zero]
      · rw [hn _ _ hm, zero_mul]
    · simp [hn _ _ hj]
  · have he : X.submatrix f f = 1 := by ext; simp [hf, Matrix.one_apply]
    simpa [he] using X.rank_submatrix_le f f
  · intro j
    refine ⟨p.proj.col (σ j), ?_, ?_, rfl⟩
    · rw [← Matrix.mulVec_single_one]; apply p.proj_mem
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => p.proj_norm _ _

end Retraction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear
