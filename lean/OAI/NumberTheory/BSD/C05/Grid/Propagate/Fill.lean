module

public import OAI.NumberTheory.BSD.C05.Grid.Propagate.Target
public import OAI.NumberTheory.BSD.C05.Grid.Sect.API
import OAI.NumberTheory.BSD.C05.Grid.Propagate.Core
import OAI.NumberTheory.BSD.C05.Grid.Sect.Volume

/-! # Propagation fill -/

namespace OAI.NumberTheory.BSD.C05

private theorem foundation [SectionAPI] : Propagate.Foundation where
  sections := by
    intro M ι fi C full d k m hd
    refine ⟨hd.hasSections, ?_, fun _ h => hd.rvol_monotone ⊥ h⟩
    intro f p W hp _ h
    have large : f.Large W p.val := by
      apply DFace.large_of_le_color _ hp (fun i => (h i).imp id And.right)
      refine DFace.subset_iff.mpr fun i => ?_
      rcases h i with he|⟨he,-⟩
      · rw [he]
        exact fun _ _ => rfl
      · rw [he]
        exact (DFace.subset_iff.mp (DFace.bottom_subset p.val)) i
    exact hd.eval_injective large
  cap_bot := Face.cap_bot
  cap_point h U := (Face.cap_dim_zero h U).trans (Face.delta_cost_dim_zero h).symm
  pd_point h := Face.pd_cost_dim_zero h
  cap_cut := by
    intro ι fi x p w t hp hc U V hU he
    rw [← he, hc.cap_add_of_pd (x.pd_of_pd hU), hp.cap, hp.cap]
  orderUnit h := h.exists_le_smul

public theorem splitCompatible [SectionAPI] : SplitCompatible :=
  @Propagate.reduce foundation (fun s => s.cost_joinFace)

end OAI.NumberTheory.BSD.C05
