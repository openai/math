module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.InterpolationEnd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.PanelMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.CutGauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Panel isomorphism from flat horizontal isomorphism
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

variable {S : Space} {T : Stage G ℝ S} {i : ℝ}

def Related (i : ℝ) (P Q : Panel T) : Prop :=
  ∃ a : Cut S, a.Iso P.box Q.box ∧ (T.gauge i).Flat a ∧
    (∀ X Y, a.image (P.den X Y) = Q.den X Y) ∧
    ∀ k, a.image (P.band k) = Q.band k

lemma Related.trans {P Q R : Panel T} (hp : Related i P Q) (hq : Related i Q R) :
    Related i P R := by
  obtain ⟨a, ha, fa, da, ba⟩ := hp
  obtain ⟨b, hb, fb, db, bb⟩ := hq
  exact ⟨_, ha.seq hb, fa.seq fb,
    fun X Y => by rw [Cut.image_seq, da, db],
    fun k => by rw [Cut.image_seq, ba, bb]⟩

lemma Related.swap {P Q : Panel T} (h : Related i P Q) :
    Related i P.swap Q.swap := by
  obtain ⟨a, ha, fa, da, ba⟩ := h
  refine ⟨a, by rwa [P.swap_box, Q.swap_box], fa, ?_, ?_⟩
  · intro X Y
    change a.image (P.cut Y X).swap.box.lo = (Q.cut Y X).swap.box.lo
    rw [Panel.swap_box, Panel.swap_box]
    exact da _ _
  · intro k
    unfold Panel.band
    rw [← T.slots.tri_dual, ← T.slots.tri_dual _ _ k]
    exact ba _

variable [FlatIso] [T2Space G] [SecondCountableTopology G]

lemma related_left (h : T.slots.Seams) (hs : GaugeSat S (range T.gauge))
    {p q r : Chart G ℝ} (fp : p.Fresh i) (fq : q.Fresh i) (fr : r.Fresh i)
    (e : p.width = r.width) (np : p.wire ≠ q.wire) (nr : r.wire ≠ q.wire) :
    Related (T := T) i ⟨p, q, np⟩ ⟨r, q, nr⟩ := by
  have dp := Chart.apart_iff.mpr np.symm
  have dr := Chart.apart_iff.mpr nr.symm
  obtain ⟨a, ha, fa, da⟩ :
      ∃ a, T.slots.HIso p r a ∧ (T.gauge i).Flat a ∧ Apart q a := by
    obtain ⟨a, ha, fa⟩ := FlatIso.iso T h i
      (hs.mono <| singleton_subset_iff.mpr ⟨i, rfl⟩) fp fr e
    obtain ⟨g, d, l⟩ := a.supported.relocate_fix (dp.prod dr)
    have ⟨lp, lr⟩ := Prod.mk.inj l
    exact ⟨g • a, by rw [← lp, ← lr]; exact ha.smul h.mobile g,
      ((T.gauge i).flat_smul ..).mpr fa, d.symm⟩
  have t : T.slots.Act q p r a := ⟨h.toGenerated, ha.horizontal, dp, dr, da⟩
  have u := T.period i
  refine ⟨T.slots.auxBox q p r a, ha.iso.wk (T.slots.bare_obj q) t.dp' t.dr' t.da',
    (u.flat_obj fp).wk (u.flat_obj fr) fa (u.flat_obj fq), ?_, t.tri_eq ha.good⟩
  intro X Y
  rw [Panel.corect, Panel.corect]
  have d {α : Type} [MulAction Sym α] {z : α} (dz : Apart q z) :
      Apart (T.slots.obj q, T.slots.slot q Y) z :=
    ((h.mobile.apart_obj dz.symm).prod (h.mobile.apart_slot dz.symm Y)).symm
  have l := ha.iso.image_corect (h.mds.has_slot p X) (h.mds.has_slot q Y)
    (T.slots.bare_obj _) (d (h.mobile.apart_obj dp)) (d (h.mobile.apart_obj dr)) (d da)
    (d (h.mobile.apart_slot dp X))
  rw [ha.slot] at l
  exact l

public theorem alike (h : T.slots.Seams) (hs : GaugeSat S (range T.gauge)) :
    Alike T := by
  intro i d e P Q hp hq
  obtain ⟨r, w, fr, n⟩ :=
    ((Local.singleton Q.q.wire).insert P.q.wire).exists_width_fresh G i d
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at n
  have a := related_left h hs hp.fresh.1 hp.fresh.2 fr
    (hp.left.trans w.symm) P.ne n.1
  have b := related_left h hs hp.fresh.2 fr hq.fresh.2
    (hp.right.trans hq.right.symm) (Ne.symm n.1) (Ne.symm n.2)
  have c := related_left h hs fr hq.fresh.2 hq.fresh.1
    (w.trans hq.left.symm) n.2 Q.ne
  exact a.trans (b.swap.trans c)

end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
