module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Strong
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action

/-! # Strong extensions intertwine actions -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong
open Sheet
variable [RFTransport] {W V : Coh} [W.Here] [V.Here]
    [Wide W.Neutral] [WideTensor W.Neutral]
    [Wide V.Neutral] [WideTensor V.Neutral]
    (F : W.Strong V) [F.Here] (P : GoodSet) [W.RRegular P] [V.RRegular P]

theorem to_rf_of_widen
    (n : (W.C.narrow W.Neutral).Map (V.C.narrow V.Neutral))
    (hn : ∀ g, (n.arr g).widen = F.c.arr g.widen) :
    (W.ract P).To (V.ract P) (F.rf P) n := by
  have ho (Y) : (n.ob Y).widen = F.c.ob Y.widen := by
    simpa only [← Arr.widen_src, Sheet.Map.src_arr, Ob.src_id]
      using congrArg Arr.src (hn Y.id)
  have hs (X : (W.R P).Ob) (Y) :
      (F.rf P).ob (X ⋆[W.ract P] Y) = (F.rf P).ob X ⋆[V.ract P] n.ob Y := by
    apply (V.rack P).table_injective
    change V.rf _ = V.rf _
    rw [rf_rf, rf_star, F.c.table_right, rf_star, ho, rf_rf]
  constructor
  intro f g
  apply (V.rack P).faithful
  · constructor
    · rw [Sheet.Map.src_arr, Action.src_star, hs, Action.src_star,
        Sheet.Map.src_arr, Sheet.Map.src_arr]
    · rw [Sheet.Map.tgt_arr, Action.tgt_star, hs, Action.tgt_star,
        Sheet.Map.tgt_arr, Sheet.Map.tgt_arr]
  · intro i
    change (V.vertex P i).arr _ = (V.vertex P i).arr _
    rwₒ [arr_vertex_rf, arr_vertex_star, Sheet.Map.arr_mul,
      arr_vertex_star, arr_vertex_rf, hn]

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
