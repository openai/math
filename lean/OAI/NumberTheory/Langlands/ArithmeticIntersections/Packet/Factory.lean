module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MegaStage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Theory
public import OAI.NumberTheory.Langlands.Port.PortObserve
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.OutcomeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheory
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Assemble
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Port
import OAI.NumberTheory.Langlands.RankUL.WindowULExists

/-! # Assembling the stage with Mega -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Epoch

theorem refinableTheory_of [OutcomeAPI] [RankQuotients.{0}] [SatTheory] [Port.Observe]
    [Mega.Build.Theory] : RefinableTheory := by
  constructor
  intro R _ P G _ _ _ _ _ _ _ _ m hm hh wires hgood W hw plug
  obtain ⟨O⟩ := OutcomeAPI.build W
  let E : Seed W m := {
    slot n := ((wires n).plug (plug n)).slot
    good n := (hgood n).plug _ (W.neutral _) (W.pos _) hm }
  obtain ⟨M,Q,refine_m,hM,hr,hput⟩ := Mega.Build.Theory.model orderFrame place_small O hw
  obtain ⟨T,hT,hs,hg⟩ := assemble Q hm hh E (fun W _ hw => Q.exists_window W hw)
  have hg' : T.gauge 0 = Q.gauge (fun _ => O.gauge) := by
    rw [hg, Source.gauges, Source.rebase_zero]
    rfl
  refine ⟨M,T,refine_m, ⟨hM,hg'.symm ▸ hr,hT,?_⟩, ?_⟩
  · rw [hg]
    apply Q.gaugeSat.mono
    rintro _ ⟨j,rfl⟩
    exact Set.mem_range_self _
  · intro p f
    rw [hs, Source.slots_zero, Seed.source_slot]
    exact hput _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
