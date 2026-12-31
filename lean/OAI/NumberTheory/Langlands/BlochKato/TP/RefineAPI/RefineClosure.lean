module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RefineAPI.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.BlochKato.TP.SlotExtensionAPI.RollClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Refine.Pull
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Voices

/-!
# Wall refinement via pullback and the roll criterion
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Torsion ED.Code Pad

theorem RefineAPI.proved [Division] [TorsionData] [Phases]
    [Division.Laws] [TorsionLaws] [PhaseLaws] [UnaryLaws] [InfiniteLaws] [Edges.IntegralAPI] :
    RefineAPI := by
  have := SlotExtensionAPI.proved
  constructor
  intro K d _ _ _ _ _ _ _ _ _ R χ w W ready panels g hw n hn t
  obtain ⟨s, flat, _⟩ := (Chart.little K).exists_flat w g.axes 0
  refine SlotExtensionAPI.roll
    W.excellent (Chart.little_H_nonneg K) (Chart.little_twins K) (fun _ => ready.sound.wt_nonneg _)
    W.scroll rfl ready.triangular panels g (g.coarsen n) hw s flat
    (n • t) t ?_
  have ratio (i u) :=
    Refine.runs_nat (W.m i) (Y.mark_active W i) (fun v v' => W.scroll.sniff i v v') u n hn
  intro I _ p κ _
  exact Refine.cut_natural (w := g.wall W.m) (v := (g.coarsen n).wall W.m)
    hn (ratio _ g.u) (ratio _ g.v) (ratio _ g.w) t _ (4*κ)

end OAI.NumberTheory.Langlands.BlochKato.TP
