module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochTheory.EpochAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.OutcomeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Assemble
import OAI.NumberTheory.Langlands.RankUL.WindowULExists

/-! # The basic epoch theorem -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Packet Epoch

theorem epochTheory_of [RankQuotients.{0}] [OutcomeAPI] [Space.ULExists] :
    EpochTheory := by
  constructor
  intro R _ P G _ _ _ _ _ _ _ _ m hm hh Q hq
  let n : Tag → ℕ := Sum.elim id (fun _ => 0)
  let B : Wires R :=
    ⟨fun t => (Q (n t)).bundle, fun _ => (hq _).neutral, fun _ => (hq _).rank_pos⟩
  let E : Seed B m := ⟨fun k => (Q k).slot, hq⟩
  obtain ⟨O⟩ := OutcomeAPI.build B
  obtain ⟨V, ⟨U⟩⟩ := Space.exists_ul orderFrame (fun _ => O.space) place_small
  obtain ⟨T, hT, hs, hg⟩ := assemble U hm hh E
    (fun W _ hw => U.exists_window W hw)
  refine ⟨V, T, hT, fun p f => ?_⟩
  rw [hs, hg, Source.slots_zero, Source.gauges_zero, Seed.source_slot]
  change _ = _ * O.gauge _
  erw [Outcome.gauge_image]
  exact (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (hq p.level).rank_pos).ne'
    ENNReal.ofReal_ne_top).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
