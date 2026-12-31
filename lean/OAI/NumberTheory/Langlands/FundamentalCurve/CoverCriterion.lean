module

public import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalCover
public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
import OAI.NumberTheory.Langlands.Faithful
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel.RegularLaw
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.Base.Coherent

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {D : B.R.wires.SubRightAct (TimeGroup G)}

public theorem IsCover.interval (h : IsCover B D) : IntervalCover B D := by
  have := h.complete
  refine ⟨⟨D.sub.metricClosed_of_complete, h.continuous, h.fix, h.extends_scalar, h.scales,
    h.dense⟩, ?_⟩
  obtain ⟨X,m,_,hm⟩ := h.regular
  have hlt : (⊥ : B.R.wires.pred X) < ⊤ :=
    lt_of_le_of_ne bot_le (ne_of_apply_ne rk ((B.R.wires.rk_bot).trans_lt hm.pos).ne)
  let n : Meter (RankIcc hlt.le) G := {
    cell E := ⟨m.cell E, bot_le, le_top⟩
    measure := m.measure
    cell_empty := RankIcc.ext m.cell_empty
    cell_univ := RankIcc.ext m.cell_univ
    cell_inter hs ht := RankIcc.ext (m.cell_inter hs ht)
    cell_union hs ht := RankIcc.ext (m.cell_union hs ht)
    cell_not_meas hs := RankIcc.ext (m.cell_not_meas hs)
    measure_apply hs := by
      rw [m.measure_apply hs, RankIcc.rk_eq, RankIcc.rk_eq, RankIcc.val_bot, sub_self, sub_zero]
  }
  exact ⟨X,_,_,hlt,n,B.D.sub.bot,B.D.sub.top,hm.haar_law,fun E _ => hm.hasLabel E,
    fun g E _ => hm.eval_cell g E⟩

public theorem IntervalCover.faithful (h : IntervalCover B D) : FaithfulCover B D := by
  obtain ⟨_,_,_,hlt,m,_,_,_,hm,he⟩ := h.interval
  have : Nontrivial (RankIcc hlt.le) := ⟨⊥, ⊤, ne_of_apply_ne RankIcc.val hlt.ne⟩
  exact ⟨h.toCoverLaws, WireSys.SubRightAct.faithful_of_meter m RankIcc.val RankIcc.val_injective hm he⟩

public theorem FaithfulCover.isCover [B.Valid] [WitnessAPI] [B.R.wires.HasTransverse]
    (t : Transverse.Tails B.R.wires.mass) (h : FaithfulCover B D) :
    IsCover B D := by
  obtain ⟨⟨hc,ha,hf,he,hs,hd⟩,hi⟩ := h
  have : D.fiber.sub.sys.Complete := hc.complete
  refine ⟨hc.complete, ha,hf,he,hs,hd,?_⟩
  obtain ⟨X,hX,m,_,hm,hg⟩ := WitnessAPI.regular_sub t D.fiber
    (ha.comp _ (continuous_const.prodMk continuous_id)) hi
  exact ⟨X,m,hX,zero_lt_one.trans_eq hX.symm,hm,hg⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
