module

public import OAI.NumberTheory.BSD.C14.Box.Point
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

/-! Point box cylinder as embedding for flags. -/

@[expose] public section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

theorem BoxStretch.embed {L M : Type*} [RankLat L] [RankLat M]
    {c : ℝ} {f : L → M} (h : BoxStretch c f)
    (hc : 0 ≤ c) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) :
    ShaFiniteness.Embed c f where
  nonneg := hc
  top := ht
  mono := h.mono
  len_eq x := by simpa [hb] using h.len_sub x ⊥
  inf := h.inf

namespace AC.Point

variable {A : AC} [A.Tensor] (P : A.Point) (B C : A.Bundle)

theorem dboxLeft_embed : ShaFiniteness.Embed C.rank (fun U => P.dbox B C U ⊤) :=
  (P.stretch_dbox_top_right B C).embed C.rank_nonneg (P.dbox_top ..) (P.dbox_bot_left ..)

theorem dboxRight_embed : ShaFiniteness.Embed B.rank (P.dbox B C ⊤) :=
  (P.stretch_dbox_top_left B C).embed B.rank_nonneg (P.dbox_top ..) (P.dbox_bot_right ..)

end AC.Point
end OAI.NumberTheory.BSD
