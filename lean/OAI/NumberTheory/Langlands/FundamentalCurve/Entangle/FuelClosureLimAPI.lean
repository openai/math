module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAPI.LimAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Stream.DryAX

/-!
# Closure of LimAPI
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

public theorem limAPI :
    LimAPI where
  bdd q hs hc he hw :=
    ⟨_, (Stream.mk (q := q) _ _ _ hs hc he hw).result⟩
  small q hs hc g he hw := by
    let S : Stream q _ :=
      ⟨_,_,_,hs,hc,
        fun X _ Y _ => (he X Y).isBoundedUnder_ge,
        fun X hx => (hw X hx).isBoundedUnder_le⟩
    exact ⟨_,S.result,S.dry_ax hw he,fun X hx => S.rest_zero hx (hw X hx)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
