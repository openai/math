module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FlatLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Panel geometry and fresh sections instantiated in stages
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

variable {S : Space} {T : Stage G ℝ S}

namespace Panel
variable (P : Panel T)

lemma pair : T.slots.Pair P.p P.q :=
  ⟨T.mds,T.mobile,P.ne⟩

lemma corect (X Y) : P.den X Y =
    (T.slots.obj P.p).corect (T.slots.obj P.q) (T.slots.slot P.p X) (T.slots.slot P.q Y) :=
  rfl

lemma den_split (X Y) : P.den X Y =
    T.slots.slotIn P.p (T.slots.obj P.q) X ⊔ T.slots.slotIn P.q (T.slots.obj P.p) Y := by
  rw [P.corect]
  exact Ivl.corect_eq (P.pair.mds.has_slot _ _) (P.pair.mds.has_slot _ _)

lemma den_fun {P' : Panel T} {a : Cut S}
    (ha : T.slots.BiHorizontal P.p P.q P'.p P'.q a) (X Y) :
    a.image (P.den X Y) ≤ P'.den X Y := by
  rw [den_split, den_split, ha.hom.image_sup (T.slots.has_slotIn ..)]
  exact sup_le_sup (ha.left X) (ha.right Y)

lemma den_join (X Y X' Y') :
    P.den (X ⊔ X') (Y ⊔ Y') = P.den X Y ⊔ P.den X' Y' := by
  have hw := P.pair.mds
  have hp := P.pair.apart
  rw [P.corect, hw.slot_sup, hw.slot_sup]
  apply Ivl.corect_sup (hw.has_slot _ _) (hw.has_slot _ _) (hw.has_slot _ _) (hw.has_slot _ _)
    (T.slots.bare_obj _)
  all_goals
    apply T.mobile.apart_slot
    apply Apart.symm
    apply T.mobile.apart_obj
  all_goals first | exact hp | exact hp.symm

end Panel

lemma stage_geometry (h : T.slots.Generated) : Geometry T where
  panel i d e := by
    obtain ⟨p,hp,hpf⟩ := Chart.exists_width_fresh G i d
    obtain ⟨q,hq,hqf,hn⟩ := (Local.singleton p.wire).exists_width_fresh G i e
    have hx : q.wire ≠ p.wire := hn
    exact ⟨⟨p,q,hx.symm⟩, ⟨hpf,hqf⟩, hp,hq⟩
  dim P := P.pair.rk_box
  has_den P X Y := (h.mds.has_slot P.p X).corect (h.mds.has_slot P.q Y)
  den_sup P := P.den_join
  has_band P k := T.slots.has_tri _ _ _
  band_cut P X Y k := h.tri_cut P.ne k X Y
  flat hp := ((T.period _).flat_box hp.1 hp.2).1
  flat_band {i P} hp := (T.period i).flat_tri h P.ne hp.1 hp.2

lemma stage_section [T2Space G] [SecondCountableTopology G]
    [SatTheory] [Detection] [SectionTheory]
    (h : T.slots.Seams) (hs : GaugeSat S (range T.gauge)) : FreshSection T := by
  intro k x y d e hw hd he i
  obtain ⟨P,hp⟩ := (stage_geometry h.toGenerated).panel i d e
  obtain ⟨X,hx,rfl⟩ := exists_fresh (G := G) hw.1.le i
  obtain ⟨Y,hy,rfl⟩ := exists_fresh (G := G) hw.2.1.le i
  rw [← hp.left] at hd
  rw [← hp.right] at he
  obtain ⟨a,ha,hr,hk,fl⟩ := T.flat_section h
    (hs.mono <| singleton_subset_iff.mpr (mem_range_self i)) (countable_singleton _) i
    (by rintro _ rfl; exact ⟨i,le_rfl,rfl⟩)
    hp.fresh.1 hp.fresh.2 hx hy P.ne hd he hw.2.2
  exact ⟨P, P.cut X Y, a, ⟨ha.hom, hr, P.den_fun ha⟩, hk,
    hp, hp.cut hx hy, fl _ rfl⟩

end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
