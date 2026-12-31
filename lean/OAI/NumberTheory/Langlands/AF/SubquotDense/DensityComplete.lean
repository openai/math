module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.LengthRanked

public section

namespace OAI.NumberTheory.Langlands.AF.SubquotDense

open Filter Topology

variable {C D : Ac} [Abel D] [Measured D] {F : AF C D}

/-- It suffices to check length completeness on wires of a subquotient-dense system. -/
theorem lengthComplete (d : F.SubquotDense) (h : ∀ X, CompleteSpace (Sb (F X))) :
    LengthComplete D := by
  rw [lengthComplete_iff]
  intro Y
  obtain ⟨X,U,i,p,hi,hp⟩ := d Y
  apply Metric.complete_of_cauchySeq_tendsto
  intro s hs
  have hs' : CauchySeq (fun n => i.push (p.pull (s n))) :=
    (i.lipschitzWith_push.comp p.lipschitzWith_pull).uniformContinuous.comp_cauchySeq hs
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hs'
  refine ⟨p.push (i.pull x), ?_⟩
  simpa [Function.comp_def, hi.pull_push, hp.push_pull] using
    ((p.continuous_push.comp i.continuous_pull).tendsto x).comp hx

end OAI.NumberTheory.Langlands.AF.SubquotDense
