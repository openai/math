module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Anchor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FoilRank

/-!
# Measuring a gap through a ticketed crossing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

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
variable {F H : MP G ι}

/-- Raw cargo constraints at width index i. -/
def path (x y : Cut S) (i : ZIdx) :=
  ((A.obj P).corect (A.obj Q) x (A.slot Q (t.trim i))) ⊓ c.hold t y

def residue (x y : Cut S) (i : ZIdx) (X Y : MP G ι) :=
  (A.lost P Q (c.D i) X Y).gap (c.path t x y i) - zMass i * (A.slot P X).gap x

/-- Western slice in the net. -/
private abbrev slice (X) :=
  c.net.hi ⊓ ((A.slotIn P (A.obj Q) X).map (zStd 1))

omit [Infinite ι] [T2Space G] in
private lemma cast_slice (hx : X.mass < P.width) : c.Cast X (c.slice X) := by
  rw [slice,c.p.mds.slotIn_eq]
  have h := c.cast_cap hx (Y := 0) (by simpa using c.hq)
  rw [c.cap_eq,Chart.cut_zero,MP.zoom_zero,add_zero] at h
  exact h

omit [Infinite ι] [T2Space G] in
private lemma slice_inf (h : (X ⊔ Y).mass < P.width) :
    c.slice (X ⊓ Y) = c.slice X ⊓ c.slice Y := by
  have d Z := (c.p.mobile.apart_obj (c.p.ws Z).symm).symm
  unfold slice slotIn
  rw [c.p.mds.slot_inf P h.le, Ivl.cyl_inf (c.p.mds.has_slot ..) (c.p.mds.has_slot ..)
    (A.bare_obj _) c.p.wa' (d _) (d _), Cut.map_inf]
  symm; rw [inf_inf_inf_comm, inf_idem]
omit [Infinite ι] [T2Space G] in
private lemma slice_rk (hx : X.mass < P.width) :
    (c.slice X).rk = c.net.hi.rk - ZRank.lead 1 (P.width + scale z * Q.width) +
      ZRank.lead 1 X.mass := by
  have e := (c.cast_slice hx).gap
  rw [Cut.gap_of_ge inf_le_left,map_sub] at e
  rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub,← e,sub_sub_cancel]

omit [Infinite ι] [T2Space G] in
private lemma join_cast (h : (X ⊔ Y).mass < P.width) {x y : Cut (zoom S 1)}
    (hx : c.Cast X x) (hy : c.Cast Y y) : c.Cast (X ⊔ Y) (x ⊔ y) := by
  have p := (MP.mass_le_mass le_sup_left).trans_lt h
  have q := (MP.mass_le_mass le_sup_right).trans_lt h
  rw [hx.eq (c.cast_slice p), hy.eq (c.cast_slice q)]
  suffices c.slice (X ⊔ Y) = c.slice X ⊔ c.slice Y by rw [← this]; exact c.cast_slice h
  have l := sup_le ((c.cast_slice p).mono (c.cast_slice h) le_sup_left)
    ((c.cast_slice q).mono (c.cast_slice h) le_sup_right)
  refine le_antisymm (Cut.gap_eq_zero.mp ?_) l
  rw [Cut.gap_of_ge l,Cut.rk_sup,← c.slice_inf h, c.slice_rk h, c.slice_rk p,
    c.slice_rk q,c.slice_rk ((MP.mass_le_mass inf_le_left).trans_lt p),
    show (X ⊔ Y).mass = X.mass + Y.mass - (X ⊓ Y).mass from
      eq_sub_of_add_eq (MP.mass_sup_add_mass_inf ..),map_sub,map_add _ X.mass]
  abel
lemma cap_fill (hx : X.mass < P.width) (hy : Y.mass < Q.width)
    (e : (X + Y.zoom z⁻¹) ⊔ c.land t = X + c.land t)
    (w : (X + c.land t).mass < P.width) :
    c.cap X Y ⊔ (c.p.side t).up.lo = c.p.flag t X := by
  unfold land at e w
  have j := c.join_cast (e ▸ w) (c.cast_cap hx hy) (c.cast_root t)
  rw [e] at j
  have hit := congrArg (· ⊔ (c.p.side t).up.lo) (j.eq (c.cast_flag t hx))
  have k : c.net.hi ⊓ (c.p.side t).up.lo ≤ (c.p.side t).up.lo := inf_le_right
  rw [sup_assoc, sup_of_le_right k, inf_comm _ (c.p.flag t X),
    inf_sup_assoc_of_le _ (c.p.has_flag ..).1,c.onto,inf_of_le_left (c.p.has_flag ..).2] at hit
  exact hit

private abbrev strait (x y) :=
  (c.p.side t).payload x ⊓ (c.hold t y).map (zStd 1)

private lemma path_rep (hx : (A.obj P).Has x) (y) :
    (c.strait t x y).ZRep (c.path t x y) := by
  refine ((c.p.payload_rep ..).inf (.std ..)).congr (.of_forall fun i => ?_)
  rw [path,Ivl.corect_eq_cyl_quot hx (c.p.mds.has_slot ..),c.p.mds.obj_quot]
  rfl
private lemma path_gap (hx : (A.obj P).Has x) (dx : Apart Q x)
    (hy : (A.obj Q).Has y) (u : c.Carries t x y)
    (fill : c.cap X Y ⊔ (c.p.side t).up.lo = c.p.flag t X) :
    (c.cap X Y).gap (c.strait t x y) = ZRank.lead 1 ((A.slot P X).gap x) := by
  rw [c.carries_iff t hx hy] at u
  have m : c.cap X Y ⊓ (c.p.side t).payload x ≤ (c.hold t y).map (zStd 1) :=
    (inf_le_inf_right _ inf_le_left).trans u
  rw [strait,Cut.gap_def,← inf_assoc,inf_of_le_left m,← Cut.gap_def]
  have h : (c.p.side t).up.lo ≤ (c.p.side t).payload x := (hx.ampSub _).1
  rw [Cut.gap_eq, ← sup_of_le_right h, ← sup_assoc,fill,sup_of_le_right h,
    ← Cut.gap_eq]
  change ((A.obj P).ampSub (t.coeff A) _).gap ((A.obj P).ampSub (t.coeff A) x) = _
  rw [(c.p.ok t).gap (c.p.mds.has_slot ..) hx (c.p.apart_coeff t (c.p.ws _))
    (c.p.apart_coeff t dx), (c.p.foil t).rank,ZRank.std_mul_lead,mul_one]

lemma sounding (hx : (A.obj P).Has x) (dx : Apart Q x)
    (hy : (A.obj Q).Has y) (u : c.Carries t x y)
    (mx : X.mass < P.width) (my : Y.mass < Q.width)
    (e : (X + Y.zoom z⁻¹) ⊔ c.land t = X + c.land t)
    (w : (X + c.land t).mass < P.width) :
    Tendsto (fun i => c.residue t x y i X Y / zMass i) thinU.f (𝓝 0) := by
  have g := c.path_gap t hx dx hy u (c.cap_fill t mx my e w)
  have a := c.cap_rep X Y
  have b := c.path_rep t hx y
  rw [a.gap b,ZRank.cls_eq_lead_iff (a.bdd_gap b)] at g
  simp only [pow_one] at g
  have l := g.sub_const ((A.slot P X).gap x)
  rw [sub_self] at l
  refine l.congr fun i => ?_
  rw [residue, sub_div,mul_div_cancel_left₀ _ (zMass_pos i).ne']

end Coast
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
