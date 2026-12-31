module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MegaStage
public import OAI.NumberTheory.Langlands.MegaLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FlatIso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FlatArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack

/-!
# Matching two slot systems in a realization

We use `FlatIso` on packets of the same width to obtain a height-zero
relation. When the packets have width one, this relation lives on
a unit product. Use the mega representation to convert it to an
integral isomorphism of the entire hub bundle.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open scoped Ac

variable {R : Arith} {W : Wires R} {M : Mega W}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {S : Space} {p q : Pack}

private theorem keys (hw : p.width = 1) : p.keys = {0} := by
  classical
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr p.zero_mem_keys) (by simp [hw])

private theorem obj_chart (T : Stage G ℝ S) (hw : p.width = 1) :
    T.slots.obj p.chart = Ivl.unit := by
  have h : T.slots.MDS := T.mds
  rw [Slots.MDS.obj_chart h, keys hw, Cut.axis_singleton_zero]

private theorem slot_chart (T : Stage G ℝ S) (hw : p.width = 1) (f) :
    T.slots.slot p.chart f = Cut.place (.single 0) (T.slot p f) := by
  rw [Slots.slot_chart, Slots.atPack, Cut.copies, keys hw, Finset.sup_singleton]
  rfl

variable [T2Space G] [SecondCountableTopology G]
    [Stabilization] [FlatIso] {T : Stage G ℝ S}

private theorem graph (h : T.Indisc) (sat : GaugeSat S {T.gauge 0})
    (hp : p.width = 1) (hq : q.width = 1) :
    ∃ r : S.pred (bip Mat.one Mat.one), (T.gauge 0) r = 0 ∧ S.len r = 1 ∧
      S.dom r = ⊤ ∧ S.ran r = ⊤ ∧ ∀ f, S.image r (T.slot p f) = T.slot q f := by
  obtain ⟨a,ha,hg⟩ := FlatIso.iso T (Stabilization.priced T h).seams 0 sat
    (p.fresh_chart _) (q.fresh_chart _) (by simp [Pack.size, hp, hq])
  have iso := ha.iso
  rw [obj_chart T hp, obj_chart T hq] at iso
  let e : Frame Mat.one := .single 0
  have le : a ≤ Cut.place (e.pair e) ⊤ := by
    apply le_trans (b := Cut.place (e.pair e) (S.prod ⊤ ⊤)) _ (Cut.place_le_place.mpr le_top)
    rw [Cut.place_prod]
    exact iso.hom.rel.2
  obtain ⟨r,rfl⟩ := (Cut.le_place_top.mp le).exists_place
  refine ⟨r, ?_, ?_, ?_, ?_, fun f => ?_⟩
  · exact ((T.gauge 0).cut_place (e.pair e) r).symm.trans hg
  · rw [← Cut.rk_place (e.pair e), ← Cut.rk_mulVal_add_rk_dom, iso.dom, iso.hom.mulVal]
    change (⊥ : Cut S).rk + (Cut.unit : Cut S).rk = _
    simp
  · apply (Cut.place_inj (e := e)).mp
    rw [Cut.place_dom e e, iso.dom]
    rfl
  · apply (Cut.place_inj (e := e)).mp
    rw [Cut.place_ran e e, iso.ran]
    rfl
  · apply (Cut.place_inj (e := Frame.single 0)).mp
    rw [Cut.place_image (.single 0) _, ← slot_chart T hp, ← slot_chart T hq]
    exact ha.slot _

theorem Full.matching {T : Stage G ℝ M.space} (h : M.Full T)
    (hp : p.width = 1) (hq : q.width = 1) :
    ∃ e : IsoA M.hub.inB M.hub.inB, ∀ f,
      (Port.ofIso e).cut (M.repCut (T.slot p f)) = M.repCut (T.slot q f) := by
  obtain ⟨r,hg,hr,h₁,h₂,hf⟩ := graph h.indisc h.sat hp hq
  obtain ⟨e,act⟩ := h.realizes.realizeIso h.toValid r hg hr h₁ h₂
  exact ⟨e,fun f => by rw [act,hf]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
