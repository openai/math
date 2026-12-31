module

public import OAI.NumberTheory.Langlands.CongruenceBlocks

/-!
# Level membership in the unipotent radical
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

open MGL

variable {n m : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma unipotent_mem_congrK {u : MGL n K} (hu : u ∈ s.unipotent K) :
    u ∈ congrK n K m ↔
      ∀ i j, s.idx i < s.idx j → ‖u.val i j‖ ≤ ‖(uniformizer K : K)‖ ^ m := by
  constructor
  · intro h i j hij
    simpa [ne_of_apply_ne s.idx hij.ne] using (mem_congrK_norm.mp h).2 i j
  · intro h
    apply mem_congrK_of_det (by rw [s.det_of_mem_unipotent hu, Units.val_one, norm_one])
    intro i j
    rw [Matrix.sub_apply]
    rcases lt_or_ge (s.idx i) (s.idx j) with hij | hij
    · rw [Matrix.one_apply_ne (ne_of_apply_ne s.idx hij.ne), sub_zero]
      exact h i j hij
    · rw [s.mem_unipotent.mp hu hij, sub_self, norm_zero]
      positivity

lemma unipotent_mem_maxK {u : MGL n K} (hu : u ∈ s.unipotent K) :
    u ∈ maxK n K ↔ ∀ i j, s.idx i < s.idx j → ‖u.val i j‖ ≤ 1 := by
  simpa using s.unipotent_mem_congrK (m := 0) hu

end OAI.NumberTheory.Langlands.Blocks
