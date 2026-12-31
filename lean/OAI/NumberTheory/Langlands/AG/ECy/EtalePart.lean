module

public import OAI.NumberTheory.Langlands.AG.ECy.Push
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import Mathlib.CategoryTheory.Limits.EpiMono

/-! Closed part of a cycle is étale restriction for a clopen. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.ECy
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
variable [ChartDimAPI k] [ECyAPI k]
variable {X Y : Space k} {n : ℤ} {f : Y ⟶ X}

lemma part_eq_pull (hx : Charted X) (hy : Charted Y) (hd : DimLE X n)
    (hf : ClosedImm f) (he : Etale f) (z : ECy X n) :
    part f z = pull f z := by
  have e : pull f (push f (part f z)) = part f z := by
    rw [pull_push (.of_closedImm hy hx hf) he ((mono_iff_isPullback _).mp hf.mono),
      pull_id, push_id]
  rw [← e]
  refine ext_coeff hy (hy.dimLE_etale hx he hd) fun y dy => ?_
  obtain ⟨r,_,c⟩ := coeff_pull hx hy he hd y dy
  rw [c, c, push_part hx hy hf hd z _ ⟨_,rfl⟩ ((hy.hasDim_etale hx he _).mpr dy)]

end OAI.NumberTheory.Langlands.AG.ECy
