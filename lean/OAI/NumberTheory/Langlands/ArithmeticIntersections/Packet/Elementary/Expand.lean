module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.Extend

/-! Station expansion theorem. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary

open Set Filter _root_.MeasureTheory TimeGroup Multiplicative
open scoped Topology NNReal

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable [T2Space G] [SecondCountableTopology G] [LinearOrder ι] {K : WordKit}

/-- Elementary slots expand to a station with partial interpolation.
This is the input to the general station theorem. -/
theorem expand (I : Input G ι K) : ∃ A, Expansion I A ∧ A.Prep := by
  choose p hp using (show ∀ n u, ∃ q, (I.wire n).Holds (u, q) from fun n => by
    have := I.complete n
    exact (I.wire n).holds_total (stationSize_pos n))
  have prep n := (I.wire n).prep (stationSize_pos n) (p n) (hp n)
  have st n {i J a} (h : (I.wire n).allows i J a) C :
      p n (.single i (strip J C a)) = (I.wire n).X i J C a :=
    (hp n _).unique (stationSize_pos n) ((I.wire n).safe_tag (stationSize_pos n) h C).holds
  have cell n {A c} (g : I.good n A c) i {a : ℝ} (ha : 0 ≤ a) (le : a ≤ A) :
      p n (.single i (c.strip a)) = (I.wire n).cell i c a := by
    rw [strip_cell]
    exact st n (I.available g i (by rwa [Real.coe_toNNReal _ ha])) _
  refine ⟨{
    toStationBase := I.toStationBase
    slot := p
    fresh := ?_
    early := ?_
    late := ?_
    weak := ?_
  }, ⟨rfl, fun n f => (hp n _).unique (stationSize_pos n)
    ((I.wire n).holds_scalar (stationSize_pos n) f), st⟩, prep⟩
  · intro n f i j h
    let H := I.gauge j (stationWord n)
    refine le_antisymm ?_ bot_le
    refine generate_single (P := fun u => H (p n u) ≤ 0) ?_ ?_ ?_ i ?_ f
    · rw [(prep n).zero, H.bot]
    · intro u v hu hv
      rw [(prep n).sup]
      exact (le_self_add.trans (H.submod _ _)).trans ((add_le_add hu hv).trans_eq (add_zero _))
    · have cont : Continuous (p n) :=
        Wire.continuous_of_pass (stationSize_pos n) (fun u v => (hp n u).pass (hp n v))
      exact ((I.semicontinuous j n).isClosed_preimage 0).preimage cont
    · intro A
      obtain ⟨δ, pos, r⟩ := (I.wire n).narrow A
      refine ⟨δ, pos, fun c hc a ha => ?_⟩
      rw [st n (r i _ hc a ha)]
      exact (I.fresh n h (r i _ hc a ha) _).le
  · intro i j h n s t a hs ht gs gt c d hd hm
    rw [Strip.profile, Strip.profile, cell n gs i s.pos.le hs, cell n gt j t.pos.le ht]
    exact I.early h n s t hs ht gs gt c hd hm
  · intro i j h n s t a hs ht gs gt c d hd hm
    rw [Strip.profile, Strip.profile, cell n gs j s.pos.le hs, cell n gt i t.pos.le ht]
    exact I.late h n s t hs ht gs gt c hd hm
  · intro n c hc ε he
    filter_upwards [I.weak n c hc ε he, Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)]
      with a w ha j
    rw [cell n hc j ha.1.le ha.2]
    exact w j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary

