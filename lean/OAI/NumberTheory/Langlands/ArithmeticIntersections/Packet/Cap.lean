module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Asymptotic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.PP.CutsBasic

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports

/-!
# The simultaneous row cost upper bound

This is where we use the co-rectangle hypothesis on the gauge,
converting to the frame representation on the parent packets.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

open RawPP

private lemma corect_push {S : PP Mat} {a b : Mat}
    (u : Idx (Mat.prod a b) → Key) (p : S.pred a) (q : S.pred b) :
    Cut.push u (S.corect p q) = Cut.push u (S.rect p ⊤) ⊔ Cut.push u (S.rect ⊤ q) := by
  have e : S.corect p q = S.rect p ⊤ ⊔ S.rect ⊤ q := by
    simp [corect,rect,cols,rows]
  obtain ⟨d,f,v,rfl⟩ := Frame.exists_factor u
  rw [e, ← Cut.place_push, ← Cut.place_push, ← Cut.place_push]
  rw [S.map_sup,Cut.place_sup]

lemma Space.Gauge.tensor_lo_le {S : Space} (h : S.Gauge)
    (I J : Ivl S) {K L} (hi : I.hi = Cut.axis K) (hj : J.hi = Cut.axis L)
    (ha : Apart I.lo J.lo) :
    h.cut (I ⊗ᵥ J).lo ≤
      ENNReal.ofReal I.rk * h.cut J.lo +
        ENNReal.ofReal J.rk * h.cut I.lo := by
  have place {X : Cut S} {K} (hx : X ≤ Cut.axis K) :
      ∃ p, X = Cut.place (Frame.keys K) p := by
    refine Cut.In.exists_place ?_
    simpa using Cut.le_axis.mp hx
  obtain ⟨p,hp⟩ := place (I.le.trans_eq hi)
  obtain ⟨q,hq⟩ := place (J.le.trans_eq hj)
  rw [hp,hq] at ha
  rw [Ivl.tensor_lo,Ivl.rk_def,Ivl.rk_def,hi,hj,hp,hq]
  simp only [Cut.axis,Cut.tensor_place, ← corect_push,
    Height.cut_place, Cut.rk_place]
  exact (h.cut_push_le ..).trans (h.corect_le p q ha.of_place.symm.of_place.symm)

namespace Rows

variable {S : Space} {T : Stage G ℝ S}

/-- Stage resources for both sides of the intersection cost argument. -/
structure Desk (T : Stage G ℝ S) extends Geometry T, SoftBook T where
  pr : T.Priced
  tail : Tail T.slots.number
  sections : FreshSection T

lemma slot_affine (r : T.Priced) (t : Tail T.slots.number)
    {i} {P : Chart G ℝ} (hp : P.Fresh i) {f} (hf : Profile.Jordan f) (hm : f.mass < P.width) :
    (T.gauge i).cut (T.slots.slot P (.single i f)) =
      ENNReal.ofReal ((P.width-f.mass)*f.moment) + intercept T.slots.number f :=
  tendsto_nhds_unique (r.tendsto_height hp hf) (r.seams.market.tendsto_affine t hf hm)

lemma sum_bound (r : T.Priced) (t : Tail T.slots.number)
    {f g} (hf : Profile.Jordan f) (hg : Profile.Jordan g)
    {P : Panel T} {i d e} (hp : P.At i d e) (hd : f.mass < d) (he : g.mass < e) :
    (T.gauge i).cut (P.sum i f g) ≤
      ENNReal.ofReal (d - f.mass) *
        (ENNReal.ofReal ((e - g.mass)*g.moment) + intercept T.slots.number g) +
      ENNReal.ofReal (e - g.mass) *
        (ENNReal.ofReal ((d - f.mass)*f.moment) + intercept T.slots.number f) := by
  have dim := r.seams.mds.rk_obj
  obtain ⟨hp,rfl,rfl⟩ := hp
  let P' := P.cut (.single i f) (.single i g)
  have hd' : (T.slots.obj P'.p).rk = P.d - f.mass := by
    rw [dim]
    change max (P.cut _ _).d 0 = _
    rw [Panel.d_cut,MP.mass_single,max_eq_left (sub_nonneg.mpr hd.le)]
  have he' : (T.slots.obj P'.q).rk = P.e - g.mass := by
    rw [dim]
    change max (P.cut _ _).e 0 = _
    rw [Panel.e_cut,MP.mass_single,max_eq_left (sub_nonneg.mpr he.le)]
  have H := (T.gauge i).tensor_lo_le _ _ rfl rfl
    ((r.seams.pair P'.ne).apart_obj.loK.symm.loK.symm)
  rw [hd',he'] at H
  unfold Panel.d Panel.e
  rw [← slot_affine r t hp.1 hf hd, ← slot_affine r t hp.2 hg he]
  exact H

end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
