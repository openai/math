module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack.Outward
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Bare triangle pricing
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif
open ArithmeticIntersections.Packet Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} [LinearOrder J] {S : Space} (T : Stage G J S)
  (k : J) (M : Motif G (Cut S)) {s : Set Wire}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [LinearOrder J] in
lemma outward_wide (Q : Chart G J) (hs : Local s) :
    Pack.outward ≤ wide s Q :=
  le_inf Pack.size_outward.le_comap (le_principal_iff.mpr (Pack.fresh_outward (hs.insert _)))

private lemma stage_bottom (q : Pack) : (T.slots.obj q.chart).lo = ⊥ := by
  rw [Slots.MDS.obj_chart (A := T.slots) T.mds]
  rfl

variable [T.slots.DivisorAlgebra]

lemma enclosure_bare (hs : Local s) :
    ∀ᶠ q in Pack.outward, M.Enclosure T k s q.chart ⊥ 0 := by
  filter_upwards [Pack.fresh_outward hs, Pack.size_outward.eventually (eventually_gt_atTop M.cap.H)]
    with q hq h
  refine ⟨q.fresh_chart _,hq,⟨(stage_bottom T q).le, bot_le⟩,bot_le,?_,?_,?_,?_⟩
  · intro P f _
    rw [Slots.Divisor.zero_apply]
    exact inf_of_le_left (Slots.MDS.has_slot (A := T.slots) T.mds _ _).1
  · simpa using h
  · intro g _
    simp
  · simp

variable {T k M}

/-- Vertical-first bare field pricing. -/
lemma Law.bare (h : Law T k) (m : M.Requests T k s) :
    ∀ᶠ q in Pack.outward, Tendsto
      (fun p : Pack =>
        (T.slots.box p.chart q.chart).size (M.tri T.slots p.chart q.chart) - p.size * M.mean.H)
      Pack.outward (𝓝 (M.fee T k q.chart ⊥)) := by
  filter_upwards [enclosure_bare T k M m.local_] with q hq
  have hz : (T.slots.obj q.chart).size ⊥ = 0 := by rw [← stage_bottom T q,Ivl.size_lo]
  simpa [square,hz] using
    (h.expansion m hq).tendsto.mono_left (outward_wide _ m.local_)

end OAI.NumberTheory.Langlands.BlochKato.Motif
