module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Coast
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FoilRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeComplement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# An anchor at one crossing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

private lemma apart_lim {S : Space} {v : Wire} {f : ℕ → Cut S} {x}
    (h : ∀ i, Apart (f i) v) (lim : Tendsto f atTop (𝓝 x)) : Apart x v := by
  choose s l w d using fun i => apart_wire.mp (h i)
  refine apart_wire.mpr ⟨_, Local.iUnion_countable l,?_,by simpa using d⟩
  intro g hg
  apply tendsto_nhds_unique ((Cut.isometry_smul g).continuous.continuousAt.tendsto.comp lim)
  exact lim.congr (fun i => ((w i).mono (Set.subset_iUnion _ i) g hg).symm)

namespace Slots

open TimeGroup _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q R : Chart G ι} {z : TimeGroup G}
variable {X Y : MP G ι} {x y : Cut S}

namespace Coast

open Langlands

variable (c : A.Coast P Q z) (t : Ticket Q)
variable [Zoom] [Infinite ι] [T2Space G]

private def Grounded (cut : Cut (zoom S 1)) (x : Cut S) : Prop :=
  (A.obj P).Has x ∧ Apart Q x ∧ (c.p.side t).payload x ≤ cut

private lemma closed (cut) : IsClosed {x | c.Grounded t cut x} := by
  apply IsSeqClosed.isClosed
  intro f x h lim
  replace h : ∀ i, c.Grounded t cut (f i) := h
  have has : (A.obj P).Has x := isClosed_Icc.mem_of_tendsto lim
    (.of_forall (fun i => (h i).1))
  have d : Apart Q x := (Chart.apart_right.mpr
    (apart_lim (fun i => Chart.apart_right.mp (h i).2.1.symm) lim)).symm
  refine ⟨has,d,?_⟩
  by_contra hn
  obtain ⟨r,pr,lt⟩ := ZRank.exists_pos_lead_lt
    (lt_of_not_ge (mt Cut.gap_nonpos.mp hn))
  obtain ⟨i,hi⟩ := ((tendsto_const_nhds.cut_gap lim).eventually
    (gt_mem_nhds ((x.gap_self).trans_lt pr))).exists
  apply lt.not_ge
  refine (Cut.gap_anti_right (h i).2.2 _).trans ?_
  change ((A.obj P).ampSub (t.coeff A) x).gap ((A.obj P).ampSub (t.coeff A) (f i)) ≤ _
  rw [(c.p.ok t).gap has (h i).1 (c.p.apart_coeff t d)
    (c.p.apart_coeff t (h i).2.1), (c.p.foil t).rank, mul_comm,
    ZRank.lead_mul_std,one_mul]
  exact ZRank.lead_le_lead.mpr hi.le

lemma anchor (hy : (A.obj Q).Has y) :
    ∃ u, IsGreatest {x | (A.obj P).Has x ∧ Apart Q x ∧ c.Carries t x y} u := by
  let cut := (c.ship t).rev.image ((c.hold t y).map (zStd 1))
  have ct := (c.has_hold t hy).map (zStd 1)
  have e : {x | (A.obj P).Has x ∧ Apart Q x ∧ c.Carries t x y} =
      {x | c.Grounded t cut x} := by
    ext x
    refine and_congr_right fun hx => and_congr_right fun _ =>
      (c.hom t).image_le_iff (hx.ampSub _) ct
  have root : c.Grounded t cut (A.obj P).lo := by
    refine ⟨(A.obj P).has_lo,(c.p.mobile.apart_obj c.p.apart.symm).loK,?_⟩
    refine (Ivl.ampSub_lo (c.p.side t).I _).trans_le ?_
    exact ((c.hom t).rel.rev.has_image _).1
  obtain ⟨u,_,hu,m⟩ := Forge.exists_maximal (c.closed t cut)
    ⟨_,fun _ hx => hx.1.2⟩ root
  rw [e]
  refine ⟨u,hu,fun x hx => le_sup_left.trans (m ?_ le_sup_right)⟩
  refine ⟨hx.1.sup hu.1, hx.2.1.supK hu.2.1, ?_⟩
  refine (Ivl.ampSub_sup _ (c.p.ok t).bare (c.p.apart_coeff t hx.2.1)
    (c.p.apart_coeff t hu.2.1)).trans_le ?_
  exact sup_le hx.2.2 hu.2.2
omit [Zoom] in
/-- If `b` preserves the source of the facets and one target test `y`, and
descends to `a` on the source side, `a` preserves fulfillment of the test. -/
private lemma maintain {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A} {D I J : Ivl S} {a b x y : Cut S}
    (h : D.Facet I J) (ha : a.Hom I I) (ba : b ≤ a)
    (full : D.hi ≤ b.dom) (base : b.image D.hi ≤ D.hi)
    (hx : I.Has x) (hy : J.Has y) (test : b.image y ≤ y)
    (w : D.hi ⊓ x ≤ y) : D.hi ⊓ a.image x ≤ y := by
  let z := D.hi ⊓ x
  have zi : z ⊔ I.lo = x := by
    rw [show z = x ⊓ D.hi from inf_comm ..,inf_sup_assoc_of_le _ hx.1,h.onto,inf_eq_left.mpr hx.2]
  rw [← zi, ha.rel.image_sup_lo,
    Cut.image_of_extends ba (inf_le_left.trans (inf_le_left.trans full)), ha.mulVal]
  have m := (Cut.image_mono le_rfl (show z ≤ D.hi from inf_le_left)).trans base
  rw [sup_comm, ← inf_sup_assoc_of_le _ m,h.match_eq,sup_comm]
  exact sup_le ((Cut.image_mono le_rfl w).trans test) (inf_le_right.trans hy.1)

end Coast

abbrev crew (A : Slots G ι S) (P R Q : Chart G ι) (a : Cut S) :=
  (A.obj P).wk (A.obj R) a (A.obj Q)

abbrev crewZ [Zoom] (A : Slots G ι S) (P R Q : Chart G ι) (a : Cut S) :=
  (A.crew P R Q a).map (zStd 1)

namespace Pair

variable (p : A.Pair P Q) (r : A.Pair R Q) {a : Cut S}

include p
lemma away {α : Type*} [MulAction Sym α] {x : α}
    (sy : Supports {Q.wire} y) (d : Apart Q x) :
    Apart (A.obj Q,y) x := by
  have e := apart_singleton.mpr (Chart.apart_right.mp d.symm)
  exact prod_apart.mpr ⟨(p.mobile.apart_obj d.symm).symm,(e.of_support (.singleton _) sy).symm⟩

lemma wa : Apart Q (A.obj P) := p.mobile.apart_obj p.apart.symm
lemma ws (X) : Apart Q (A.slot P X) := p.mobile.apart_slot p.apart.symm _

lemma wa' : Apart (A.obj Q) (A.obj P) := (p.mobile.apart_obj p.wa.symm).symm

include r in
lemma crew_hom (h : a.Hom (A.obj P) (A.obj R)) (d : Apart Q a) :
    (A.crew P R Q a).Hom (A.box P Q) (A.box R Q) :=
  h.wk (A.bare_obj _) p.wa' r.wa' (p.mobile.apart_obj d.symm).symm

include r in
lemma crew_iso (h : a.Iso (A.obj P) (A.obj R)) (d : Apart Q a) :
    (A.crew P R Q a).Iso (A.box P Q) (A.box R Q) :=
  h.wk (A.bare_obj _) p.wa' r.wa' (p.mobile.apart_obj d.symm).symm

variable [Zoom] [Infinite ι] [T2Space G]

lemma crew_le (t : Ticket Q) (a : Cut S) :
    A.crewZ P P Q a ≤ (A.obj P).ampRel (A.obj P) (t.coeff A) a := by
  rw [crewZ,crew,Cut.map_wk]
  apply Ivl.Fwd.wk (.refl _) (.refl _) _ le_rfl
  have f := Ivl.ZRep.std 1 (A.obj Q)
  have b := (p.foil t).zRep
  have q i := p.mds.isQuot Q (t.trim i)
  exact ⟨f.lo.le b.lo (.of_forall fun i => (q i).lo_le), f.hi.le b.hi
    (.of_forall fun i => (q i).hi_eq.ge)⟩

end Pair
namespace Coast

variable (c : A.Coast P Q z) (t : Ticket Q) {a : Cut S}

lemma hold_eq (hy : (A.obj Q).Has y) :
    c.hold t y = (A.obj P).corect (A.obj Q) (A.slot P (c.land t)) y := by
  rw [Ivl.corect_comm,Ivl.corect_eq_cyl_quot hy (c.p.mds.has_slot ..),c.p.mds.obj_quot]

lemma hold_le (hy : (A.obj Q).Has y) (sy : Supports {Q.wire} y)
    (ha : a.Hom (A.obj P) (A.obj P)) (da : Apart Q a)
    (land : a.image (A.slot P (c.land t)) ≤ A.slot P (c.land t)) :
    (A.crew P P Q a).image (c.hold t y) ≤ c.hold t y := by
  have d := c.p.away sy c.p.wa
  rw [hold_eq _ _ hy, crew, ha.rel.image_corect' (c.p.mds.has_slot ..)
    hy (A.bare_obj _) d d (c.p.away sy da) (c.p.away sy (c.p.ws _))]
  exact inf_le_right.trans (Ivl.corect_mono _ _ land le_rfl)

variable [Zoom] [Infinite ι] [T2Space G]

lemma carries_image (hy : (A.obj Q).Has y) (sy : Supports {Q.wire} y)
    (hx : (A.obj P).Has x) (dx : Apart Q x)
    (h : c.Carries t x y)
    (ha : a.Hom (A.obj P) (A.obj P)) (da : Apart Q a)
    (land : a.image (A.slot P (c.land t)) ≤ A.slot P (c.land t))
    (base : (A.crewZ P P Q a).image c.net.hi ≤ c.net.hi) :
    c.Carries t (a.image x) y := by
  rw [c.carries_iff t hx hy] at h
  rw [c.carries_iff t (ha.rel.has_image _) hy]
  have dc := c.p.apart_coeff t da
  have ok := c.p.ok t
  have e : (c.p.side t).payload (a.image x) =
      ((A.obj P).ampRel (A.obj P) (t.coeff A) a).image ((c.p.side t).payload x) :=
    (ok.image ok dc ha.rel hx (c.p.apart_coeff t dx)).symm
  rw [e]
  refine maintain (c.facet t) (ok.hom ok dc ha) (c.p.crew_le t _) ?_ base
    (hx.ampSub _) ((c.has_hold t hy).map _) ?_ h
  · rw [crewZ,← Cut.map_dom,(c.p.crew_hom c.p ha da).dom]
    change _ ≤ ((A.box P Q).map _).hi
    rw [box,Ivl.map_tensor]
    exact c.sub_net.hi_le
  rw [crewZ,← Cut.map_image]
  exact Cut.map_mono _ (c.hold_le t hy sy ha da land)
end Coast

/-- Respecting one slot. -/
def Keeps (A : Slots G ι S) (P R : Chart G ι) (a : Cut S) (X : MP G ι) :=
  a.image (A.slot P X) ≤ A.slot R X

namespace Coast

variable [Zoom] [Infinite ι] [T2Space G]
variable (c : A.Coast P Q z) (t : Ticket Q)

/-- Afloat cargo can be enlarged to include its images under arbitrary
(including non-disjoint) packet endos, given flag conditions
ensuring disjoint endos preserve the net. -/
lemma enclose {E : Set (MP G ι)}
    (hy : (A.obj Q).Has y) (sy : Supports {Q.wire} y)
    (hx : (A.obj P).Has x) (dx : Apart Q x)
    (h : c.Carries t x y)
    (land : c.land t ∈ E)
    (base : ∀ a : Cut S, a.Hom (A.obj P) (A.obj P) → Apart Q a →
      (∀ X ∈ E, A.Keeps P P a X) → (A.crewZ P P Q a).image c.net.hi ≤ c.net.hi) :
    ∃ u, (A.obj P).Has u ∧ Apart Q u ∧ c.Carries t u y ∧
     ∀ a : Cut S, a.Hom (A.obj P) (A.obj P) →
       (∀ X ∈ E, A.Keeps P P a X) → a.image x ≤ u := by
  obtain ⟨u,⟨hu,du,w⟩,great⟩ := c.anchor t hy
  refine ⟨u,hu,du,w,fun a ha test => ?_⟩
  obtain ⟨g,d,e⟩ := Supported.relocate_fix a.supported
    (c.p.apart.symm.prod (dx.prod du))
  change (g • P,g • x,g • u) = _ at e
  simp only [Prod.mk.injEq] at e
  have hom := ha.smul g
  rw [c.p.mobile.smul_obj,e.1] at hom
  have keeps X (m : X ∈ E) : A.Keeps P P (g • a) X := by
    have f := Cut.smul_mono g (test X m)
    dsimp only at f
    rw [Cut.smul_image,c.p.mobile.smul_slot,e.1] at f
    exact f
  rw [← Cut.smul_le_smul g, Cut.smul_image, e.2.1,e.2.2]
  exact great ⟨hom.rel.has_image _, d.symm.imageK dx,
    c.carries_image t hy sy hx dx h hom d.symm (keeps _ land) (base _ hom d.symm keeps)⟩

end Coast
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
