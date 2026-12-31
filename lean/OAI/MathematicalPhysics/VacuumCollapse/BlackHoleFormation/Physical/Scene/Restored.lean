module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Restore

/-!
# Curvature bound toward the past in the retained early region
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Restored

set_option autoImplicit false
open SmoothBranching

open Set
variable {S : Scene} {f : News} {p : Place S.N}

/-- High curvature receives from a compact; a diamond therefore controls
all the high curvature in the early past of a compact. -/
public lemma bound_past (h : S.Restored p f)
    {K : Set S.N} (hc : IsCompact K) (hk : K ⊆ S.D) :
    ∃ B, ∀ x ∈ S.E0 ∩ S.W, x ∈ S.h.past S.D K → |S.g.kretsch x| ≤ B := by
  obtain ⟨L, hl, hlc, M, hp⟩ := h.curvature
  obtain ⟨N, hn⟩ := h.bound ((h.ghD.diamond hlc
    (hl.trans (S.dawnR.trans S.RD)) hc hk).inter_right
      (isClosed_closure (s := S.E)))
    (fun _ hx =>
      let hd := S.h.future_subset hx.1.1
      (S.D_early (h.closedE ⟨hx.2, h.DA hd⟩)).mp hd)
  refine ⟨max M N, fun x hx hk => ?_⟩
  rcases le_or_gt |S.g.kretsch x| M with hb|hb
  · exact le_max_of_le_left hb
  · obtain ⟨y, hy, hyx⟩ := hp x hx hb
    exact le_max_of_le_right (hn x
      ⟨⟨⟨⟨y, hy, hyx.mono S.E0D⟩, hk⟩, subset_closure (h.subE0 hx.1)⟩, hx.2⟩)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Restored
