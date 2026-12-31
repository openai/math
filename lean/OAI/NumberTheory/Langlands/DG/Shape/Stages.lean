module

public import OAI.NumberTheory.Langlands.DG.PreShape.Conil
public import OAI.NumberTheory.Langlands.DG.Shape.Edge

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable (K : Shape)

/-- Finite stages of conilpotence. -/
def stage : ℕ → K.Sub
  | 0 => ⊥
  | n+1 => fun i j => K.eps.ker ⊓ (K.reducedSpan (stage n) i j).comap K.reduced

theorem mem_stage {i j} {x : K.edge i j} (n) :
    x ∈ K.stage (n+1) i j ↔
      K.eps x = 0 ∧ K.reduced x ∈ K.reducedSpan (K.stage n) i j := by
  rw [stage]
  rfl

theorem stage_mono : Monotone K.stage := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [stage]; exact bot_le
  | succ n h =>
    intro i j x
    rw [mem_stage,mem_stage]
    exact fun hx => ⟨hx.1,K.reducedSpan_mono h _ _ hx.2⟩

theorem exists_stage {i j} {x : K.edge i j} (e : K.eps x = 0) :
    ∃ n, x ∈ K.stage n i j := by
  have hd i j : Monotone (fun n => K.stage n i j) := fun _ _ h => K.stage_mono h i j
  apply (Submodule.mem_iSup_of_directed _ (hd i j).directed_le).mp
  refine K.conil (fun i j => ⨆ n, K.stage n i j) ?_ i j x e
  intro i j _ a _ ea ha
  have r : K.reduced a ∈ ⨆ n, K.reducedSpan (K.stage n) i j := by
    refine PreShape.reducedSpan_le ?_ ha
    intro k y z p q hy ey sy hz ez sz
    obtain ⟨m,my⟩ := (Submodule.mem_iSup_of_directed _ (hd k j).directed_le).mp sy

    obtain ⟨n,nz⟩ := (Submodule.mem_iSup_of_directed _ (hd i k).directed_le).mp sz
    exact Submodule.mem_iSup_of_mem (max m n) (PreShape.join_mem
      hy ey (hd _ _ (le_max_left _ _) my)
      hz ez (hd _ _ (le_max_right _ _) nz))
  have hr : Monotone (fun n => K.reducedSpan (K.stage n) i j) :=
    fun _ _ h => K.reducedSpan_mono (K.stage_mono h) i j
  obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed _ hr.directed_le).mp r
  exact Submodule.mem_iSup_of_mem (n+1) ((K.mem_stage n).mpr ⟨ea,hn⟩)

end Shape
end OAI.NumberTheory.Langlands.DG
