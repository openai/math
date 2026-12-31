module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Test

/-! # Stitching contraction

A generic trace comparison for dropping from row-addressed elementary probes
to a stitched-up wire in port space. Disjoint-support contraction columnwise.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extract

open Entangle Matrix

variable {ι J H : Type} [Fintype J] [DecidableEq H]
variable (v : J → ι → ℝ) (t : J → H) (w : J → ℝ)

def stitch : Matrix ι H ℝ := of fun i h =>
  ∑ j with t j = h, w j * v j i

lemma stitch_col (h : H) :
    (fun i => stitch v t w i h) =
      ∑ j with t j = h, w j • v j := by
  ext; simp [stitch]

variable [Fintype H]

lemma stitch_mul (x : H → ℝ) (i) :
    (stitch v t w *ᵥ x) i = ∑ j, w j * v j i * x (t j) := by
  simp_rw [stitch, mulVec, dotProduct, of_apply, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

variable [Fintype ι]


lemma stitch_contract (hw : ∀ h, ∑ j with t j = h, w j ^ 2 ≤ 1)
    (x : ι → ℝ) :
    ∑ h, (x ⬝ᵥ fun i => stitch v t w i h) ^ 2 ≤ ∑ j, (x ⬝ᵥ v j)^2 := by
  rw [← Finset.sum_fiberwise _ t]
  refine Finset.sum_le_sum fun h _ => ?_
  simp_rw [stitch_col, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ w (fun j => x ⬝ᵥ v j)).trans ?_
  exact mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (hw h)

private lemma dot_outer (x u : ι → ℝ) :
    x ⬝ᵥ vecMulVec u u *ᵥ x = (x ⬝ᵥ u)^2 := by
  rw [vecMulVec_mulVec, dotProduct_comm u, dotProduct_smul, sq]
  rfl

lemma stitch_tests (hw : ∀ h, ∑ j with t j = h, w j ^ 2 ≤ 1)
    (a) :
    (∑ j, probe a (v j)) - (∑ h, probe a fun i => stitch v t w i h) ∈ tests ι := by
  intro b
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hermitian_sym .., fun x => ?_⟩
  simp only [star_trivial, map_sub, map_sum, sym_probe, Pi.sub_apply, Finset.sum_apply]
  by_cases e : b = a
  · simp only [probe_apply, ite_eq_left e, sub_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum,
      dot_outer]
    exact sub_nonneg.mpr (stitch_contract v t w hw x)
  simp [probe_apply, e]

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extract
