module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.GroundLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets.Close
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationEarly
public import OAI.NumberTheory.Langlands.Base.PalettesBase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Dance.Cast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.Base.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Compose
import OAI.NumberTheory.Langlands.PlaceTowerComp

/-!
# Combining ingredients of the toric pipeline
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

open ArithmeticGeometry.Langlands
open First Mixed Deck Axis Arith

public theorem prepared
    [OfferAPI] [BidAPI] [BoxBranchAPI] [ResonanceTheory]
    [WidthTheory] [ScoutTheory] [Pave.Theory]
    [HaveCanSpec] [Win.RoomAPI] {B : Base} [B.Valid] [B.R.GroupingKit]
    (zero : ∀ {x : Hub B.R} {r K}, 0 ≤ r → x.X.Neutral → x.X.rank = 0 →
      Palettes.Good B.pal K → x.Works B.pal K r 0) :
    Prepared B := by
  obtain ⟨τ⟩ : Nonempty PlaceTower := inferInstance
  intro H F
  obtain ⟨k,hk⟩ := τ.cofinal F
  obtain ⟨M,h⟩ := OfferAPI.plan (frame H.g) τ B
  have pow : Issued M := { full := h.upgrade.1, invoice := h.upgrade.2 }
  have good := B.palGood
  refine ⟨_,Set.Iic_subset_Iic.mpr hk,Grounded.stage ?_ h⟩
  refine ⟨?_,fun {_} fin {_} e => Station.Scene.laws Meets.verified good fin e⟩
  intro a W S hs
  have pos := area_pos hs.pos
  rcases W.nonneg.eq_or_lt with e|e
  · rw [← e]
    exact zero pos.le hs.neutral (by rw [hs.rank, ← e, mul_zero])
      (good.mono (Set.subset_univ _) (Set.mem_Iic.mpr bot_le))
  rw [← hs.rate]
  exact (WidthTheory.works (power M) pos e hs.neutral hs.resonate hs.covers
    (hs.sync e).1 (hs.sync e).2).1

open Dance

public theorem aggregated
    [LimitSpecAPI] [HaveCanSpec] [Agg.API] [Agg.LocAPI] [HubTransferAPI] [Avg.HubAPI]
    {B : Base} [B.Valid]
    (s : B.Home Dance.U) [IsDense s.p.T]
    (neutrals : ∀ r : ℝ, 0 < r → ∃ X : B.R.Bundle, X.Neutral ∧ X.rank = r)
    (prep : Prepared B) : Assembled B := by
  choose d hd using fun i => Avg.exists_valid (J := Dance.C i) neutrals
  refine assembled ⟨s.p,d⟩ ⟨hd,fun _ => inferInstance⟩ (Palettes.ready B) ?_ prep
  intro F v
  let b := s.place F (.finite v)
  exact ⟨b,LimitSpecAPI.dense b _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
