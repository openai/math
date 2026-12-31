module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Reef
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn
import OAI.NumberTheory.Langlands.MPZoomBasic

/-!
# Crossing along a survey seam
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

structure Coast (A : Slots G ι S) (P Q : Chart G ι) (z : TimeGroup G)
    extends Reef A P Q z where
  wide : scale z * Q.width < P.width

namespace Coast

open Langlands

variable (c : A.Coast P Q z) (t : Ticket Q)

def land (_ : A.Coast P Q z) (t : Ticket Q) := t.G₀.zoom z⁻¹

abbrev west := P.cut (c.land t)
abbrev bay := A.box (c.west t) Q

lemma mass : (c.land t).mass = scale z * Q.width := by
  rw [land,MP.mass_zoom,scale_inv,t.mass,div_inv_eq_mul,mul_comm]

lemma lt : (c.land t).mass < P.width := (c.mass t).trans_lt c.wide

lemma width : (c.west t).width = P.width - scale z * Q.width := by
  rw [west,Chart.width_cut,c.mass]

lemma pos : 0 < (c.west t).width := by rw [c.width]; exact sub_pos.mpr c.wide

lemma quot : (c.bay t).IsQuot (A.box P Q) :=
  (c.p.mds.isQuot ..).tensor (.refl _)

lemma pair : A.Pair (c.west t) Q := ⟨c.p.mds,c.p.mobile,c.p.sep⟩

/-- Passenger on the first bank. -/
abbrev spur (X) := A.slotIn (c.west t) (A.obj Q) X
/-- Passenger on the second bank. -/
abbrev hold (y) := (A.obj Q).cyl (A.obj (c.west t)) y

lemma has_spur (X) : (c.bay t).Has (c.spur t X) := A.has_slotIn ..

lemma has_hold (hy : (A.obj Q).Has y) : (c.bay t).Has (c.hold t y) := by
  rw [bay,A.box_comm]
  exact hy.cyl _

variable [Zoom]

lemma cap_eq (X Y) :
    c.cap X Y = c.net.hi ⊓ ((A.box (P.cut X) (Q.cut Y)).lo.map (zStd 1)) := by
  change _ = c.net.hi ⊓ ((A.box _ _).map (zStd 1)).lo
  rw [box,Ivl.map_tensor]

lemma cast_spur (hx : X.mass < (c.west t).width) :
    c.Cast (X + t.G₀.zoom z⁻¹)
      (c.net.hi ⊓ ((c.spur t X).map (zStd 1))) := by
  have l : (c.land t + X).mass < P.width := by
    rw [west,Chart.width_cut] at hx
    rw [MP.mass_add]; linarith
  have g := c.cast_cap l (Y := 0) (by simpa using c.hq)
  rw [c.cap_eq,Chart.cut_zero,MP.zoom_zero,add_zero,← Chart.cut_cut] at g
  rw [spur,c.p.mds.slotIn_eq,add_comm]
  exact g

lemma cast_hold (hy : Y.mass < Q.width) :
    c.Cast (t.G₀.zoom z⁻¹ + Y.zoom z⁻¹)
      (c.net.hi ⊓ ((c.hold t (A.slot Q Y)).map (zStd 1))) := by
  have g := c.cast_cap (c.lt t) hy
  rw [c.cap_eq,A.box_comm] at g
  change c.Cast _ (c.net.hi ⊓ ((A.slotIn Q (A.obj (c.west t)) Y).map (zStd 1)))
  rw [c.p.mds.slotIn_eq]
  exact g

abbrev port := (c.bay t).map (zStd 1)

lemma port_quot : (c.port t).IsQuot (A.aboard P Q) := by
  have e : (A.box P Q).map (zStd 1) = A.aboard P Q := Ivl.map_tensor ..
  rw [← e]
  exact ⟨Cut.map_mono _ (c.quot t).lo_le, congrArg (Cut.map _) (c.quot t).hi_eq⟩

variable [Infinite ι] [T2Space G]

abbrev ship := c.net.mirror (c.p.side t).up (c.port t)

lemma facet : c.net.Facet (c.p.side t).up (c.port t) := by
  have d := c.cast_cap (c.lt t) (Y := 0) (by simpa using c.hq)
  rw [c.cap_eq,Chart.cut_zero,MP.zoom_zero,add_zero] at d
  exact ⟨c.fwd t,c.sub_net.fwd.trans (c.port_quot t).fwd,c.onto t,
    (c.cast_root t).eq d⟩

lemma hom : (c.ship t).Hom (c.p.side t).up (c.port t) :=
  (c.facet t).hom

lemma spurs (hx : X.mass < (c.west t).width) :
    (c.ship t).rev.image ((c.spur t X).map (zStd 1)) = c.p.flag t X := by
  have h : X.mass < P.width := by
    rw [west,Chart.width_cut] at hx
    exact hx.trans_le (sub_le_self _ (MP.mass_nonneg _))
  exact (c.facet t).sym_preimage (c.p.has_flag ..) ((c.has_spur ..).map _)
    ((c.cast_flag t h).eq (c.cast_spur t hx))

lemma holds (hx : X.mass < P.width) (hy : (X.zoom z).mass < Q.width) :
    (c.ship t).rev.image ((c.hold t (A.slot Q (X.zoom z))).map (zStd 1)) =
      c.p.flag t X := by
  refine (c.facet t).sym_preimage (c.p.has_flag ..)
    ((c.has_hold t (c.p.mds.has_slot ..)).map _) ((c.cast_flag t hx).eq ?_)
  rw [add_comm]
  simpa [MP.zoom_zoom] using c.cast_hold t hy

/-- Riding property for an amplified input against a target passenger. -/
def Afloat (u : Cut (zoom S 1)) (y : Cut S) : Prop :=
  (c.ship t).image u ≤ (c.hold t y).map (zStd 1)

lemma afloat_iff {u} (hu : (c.p.side t).up.Has u)
    (hy : (A.obj Q).Has y) :
    c.Afloat t u y ↔ c.net.hi ⊓ u ≤ (c.hold t y).map (zStd 1) :=
  (c.facet t).image_le hu ((c.has_hold t hy).map _)

def Carries (x y : Cut S) := c.Afloat t ((c.p.side t).payload x) y

lemma carries_iff (hx : (A.obj P).Has x) (hy : (A.obj Q).Has y) :
    c.Carries t x y ↔ c.net.hi ⊓ (c.p.side t).payload x ≤ (c.hold t y).map (zStd 1) :=
  c.afloat_iff t (hx.ampSub _) hy

lemma carries_slot (hx : X.mass < P.width) (hy : Y.mass < Q.width)
    (le : X.zoom z ≤ Y) :
    c.Carries t (A.slot P X) (A.slot Q Y) := by
  rw [Carries,Afloat,(c.hom t).image_le_iff (c.p.has_flag ..)
    ((c.has_hold t (c.p.mds.has_slot ..)).map _)]
  rw [← c.holds t hx ((MP.mass_le_mass le).trans_lt hy)]
  exact Cut.image_mono le_rfl (Cut.map_mono _
    (Ivl.cyl_mono _ _ (c.p.mds.slot_mono Q le)))

end Coast
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
