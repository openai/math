module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Graft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Glue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FanOrder.Fan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StageSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.ForumPull

/-!
# Integer epochs by adjoining a fan, then arbitrary orders
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum

private theorem equal {T F : Forum G ι S}
    (s : T.slot = F.slot) (g : T.gauge = F.gauge)
    (d : T.good = F.good) (h : T.horizon = F.horizon) : T = F := by
  obtain ⟨⟨⟩⟩ := T
  obtain ⟨⟨⟩⟩ := F
  cases s; cases g; cases d; cases h; rfl

variable {κ I : Type} [LinearOrder κ] {R : Space} {U : UFrame I}
  [RankQuotients.{0}]

theorem Graft.reindex (P : Graft ι κ U) (T : Forum G ι S)
    (Q : Space.UL U (fun _ => S) R)
    (σ : ι ↪o κ) (hs : ∀ n, P.send n ∘ σ = id) :
    (P.forum T Q).reindex σ = T.ul Q := by
  have h n i : P.send n (σ i) = i := congrFun (hs n) i
  apply equal
  · funext p f
    change Q.cls (fun n => T.slot p ((f.mapDomain σ).mapDomain (P.send n))) = _
    simp_rw [← Finsupp.mapDomain_comp, hs, Finsupp.mapDomain_id]
    rfl
  · funext i
    change Q.gauge (fun n => T.gauge (P.send n (σ i))) = _
    simp_rw [h]
    rfl
  · rfl
  · funext j i c d
    change Q.window (fun n => T.horizon (P.send n (σ j)) (P.send n (σ i)) c d) = _
    simp_rw [h]
    rfl

theorem glow_of_ul (T : Forum G ι S) (Q : Space.UL U (fun _ => S) R)
    (g : (T.ul Q).Glows) : T.Glows := by
  obtain ⟨gs, h, E, he⟩ := g
  have s := T.strong_of_ul Q gs
  refine ⟨s, h, E, he.toHasHeightLaw, ?_, he.energy, ?_⟩
  · intro i p b hb f
    simpa only [ul_slot, ul_gauge, Q.gauge_diag] using he.cost_eq i p b hb f
  · have eq : (T.ul Q).slots.number = T.slots.number := (T.stage s).ul_number Q
    rw [← eq]
    exact he.cert

open FanOrder

variable [Space.ULExists] [WeakEnergy] [Stabilization]
  [T2Space G] [SecondCountableTopology G]

theorem glow_int (T : Forum G ℤ S) (hw : T.Weak) (hi : T.Indisc) : T.Glows := by
  let P : Graft ℤ Index UFrame.omega := ⟨put, fun h => UFrame.omega_le_atTop (put_lt h)⟩
  obtain ⟨R, ⟨Q⟩⟩ := S.exists_diag_omega
  have ind : (P.forum T Q).Indisc := P.indisc T Q hi
  have g := glow (P.forum T Q) (P.weak T Q hw) ind
  apply T.glow_of_ul Q
  rw [← P.reindex T Q center put_center]
  exact g.reindex ind center

theorem glow_order [NoMinOrder ι] [NoMaxOrder ι] [Nonempty ι]
    (T : Forum G ι S) (hw : T.Weak) (hi : T.Indisc) : T.Glows := by
  let i : ι := Classical.ofNonempty
  apply Forum.glow_of_cover hi i
  intro j
  obtain ⟨σ, a, b, ea, eb⟩ := FanOrder.pair i j
  exact ⟨ℤ, inferInstance, inferInstance, inferInstance, σ, a, b, ea, eb,
    glow_int _ (T.reindex_weak σ hw) (T.reindex_indisc σ hi)⟩

end Forum

theorem weakDLO_aux [RankQuotients.{0}] [Space.ULExists] [WeakEnergy]
    [Stabilization] : WeakDLO where
  strong T hw hi := (T.glow_order hw hi).1
  certify T hw hi := (T.glow_order hw hi).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
