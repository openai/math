module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Lace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Facet
import OAI.NumberTheory.Langlands.MPZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# Survey lace in magnification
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

/-- Seam with kernel laws in arbitrary center. -/
structure Reef (A : Slots G ι S) (P Q : Chart G ι) (z : TimeGroup G) where
  p : A.Pair P Q
  hp : 0 < P.width
  hq : 0 < Q.width
  f : ZIdx → Profile G
  band : Band thinU.f z f zMass
  D : ZIdx → Cut S
  lace : A.Lace P Q band D False

namespace Reef

open Langlands

variable [Zoom] (r : Reef A P Q z)

def net : Ivl (zoom S 1) := (A.aboard P Q).sub (zCut 1 r.D)

lemma sub_net : r.net.IsSub (A.aboard P Q) := Ivl.isSub_sub ..

lemma net_rep :
    r.net.ZRep (fun i => (A.box P Q).sub (r.D i)) :=
  (A.rep_aboard ..).sub ((A.rep_aboard ..).hi.of_le (.of_forall fun i => (r.lace.has i).2))

lemma rep : r.net.hi.ZRep r.D :=
  r.net_rep.hi.congr (.of_forall fun i => (r.lace.has i).sub_hi)

/-- Cast of a combined profile in a net. -/
def Cast (F : MP G ι) (x : Cut (zoom S 1)) : Prop :=
  ∃ X Y X₀ Y₀, Seam.Bend False thinU.f z zMass P.width Q.width X Y X₀ Y₀ ∧
    F = X₀ + Y₀.zoom z⁻¹ ∧
    x.ZRep (fun i => A.lost P Q (r.D i) (X i) (Y i))

section

variable {r} {x y : Cut (zoom S 1)} {F H : MP G ι}

lemma Cast.gap (hx : r.Cast F x) :
    r.net.hi.gap x = ZRank.lead 1 (P.width + scale z * Q.width - F.mass) := by
  obtain ⟨_,_,X₀,Y₀,k,rfl,h⟩ := hx
  have e : P.width + scale z * Q.width - (X₀ + Y₀.zoom z⁻¹).mass =
      Seam.target z P.width Q.width X₀ Y₀ := by
    rw [MP.mass_add,MP.mass_zoom,scale_inv,div_inv_eq_mul,Seam.target]; ring
  rw [e,r.rep.gap h,ZRank.cls_eq_lead_iff (r.rep.bdd_gap h)]
  simp only [pow_one]
  exact (IsScale.match_const_iff _).mp (r.lace.loss k)

lemma Cast.mono (hx : r.Cast F x) (hy : r.Cast H y) (le : F ≤ H) : x ≤ y := by
  obtain ⟨_,_,_,_,k,ex,h⟩ := hx
  obtain ⟨_,_,_,_,k',ey,g⟩ := hy
  rw [← Cut.gap_eq_zero,h.gap g,ZRank.cls_eq_zero_iff (h.bdd_gap g)]
  simp only [pow_one]
  refine (r.band.isScale.match_const_iff).mp ⟨?_,r.band.isScale.of_eventually
    (.of_forall fun i => by rw [zero_mul]; apply Cut.gap_nonneg)⟩
  simpa only [Seam.combine,← ex,← ey,tsub_eq_zero_of_le le, MP.mass_zero]
    using r.lace.gap k k'

lemma Cast.eq (hx : r.Cast F x) (hy : r.Cast F y) : x = y :=
  le_antisymm (hx.mono hy le_rfl) (hy.mono hx le_rfl)

end

/-- Knee of two standard cuts in the magnification. -/
abbrev cap (X Y : MP G ι) :=
  r.net.hi ⊓ (A.aboard (P.cut X) (Q.cut Y)).lo

lemma cap_rep (X Y) :
    (r.cap X Y).ZRep (fun i => A.lost P Q (r.D i) X Y) :=
  r.rep.inf (A.rep_aboard ..).lo

lemma cast_left (hx : X.mass < P.width) {Y : ZIdx → MP G ι} {Y₀}
    (hy : HalfKnee Q.width Y Y₀)
    {x} (h : x.ZRep (fun i => A.lost P Q (r.D i) X (Y i))) :
    r.Cast (X + Y₀.zoom z⁻¹) x := by
  refine ⟨_,_,_,_,⟨⟨tendsto_const_nhds,hy.lim,?_,hy.le⟩,False.elim,False.elim⟩,rfl,h⟩
  have e := tendsto_zMass.const_mul (scale z)
  rw [mul_zero] at e
  exact e.eventually (ge_mem_nhds (sub_pos.mpr hx))

lemma cast_cap (hx : X.mass < P.width) (hy : Y.mass < Q.width) :
    r.Cast (X + Y.zoom z⁻¹) (r.cap X Y) :=
  r.cast_left hx (.const hy) (r.cap_rep ..)

variable [Infinite ι] [T2Space G] (t : Ticket Q)

lemma cast_flag (hx : X.mass < P.width) :
    r.Cast (X + t.G₀.zoom z⁻¹) (r.net.hi ⊓ r.p.flag t X) :=
  r.cast_left hx t.half (r.rep.inf (r.p.flag_rep ..))

lemma cast_root :
    r.Cast (t.G₀.zoom z⁻¹) (r.net.hi ⊓ (r.p.side t).up.lo) := by
  simpa only [zero_add,Pair.flag_zero] using r.cast_flag t (X := 0) (by simpa using r.hp)

lemma fwd : r.net.Fwd (r.p.side t).up :=
  r.sub_net.fwd.trans (r.p.up_quot t).fwd

lemma onto : r.net.hi ⊔ (r.p.side t).up.lo = (r.p.side t).up.hi := by
  apply Ivl.fills (r.fwd t)
  rw [(r.cast_root t).gap,MP.mass_zoom,scale_inv,div_inv_eq_mul,t.mass,mul_comm Q.width,
    add_sub_cancel_right,r.p.up_rank t r.hp]

end Reef
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
