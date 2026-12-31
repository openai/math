module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaPitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Carrier
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.Subaction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpZoom

/-!
# Microscopic carrier test as a raw stitch cost
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

open _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q R : Chart G ι} {F : MP G ι}
variable {W : Chart G ι → Cut S} {x y a : Cut S}

lemma Generated.image_clip (h : A.Generated) (dp : Apart Q P)
    {k} {x} (hx : (A.delta k P Q).Has x) (F) :
    (A.clip k P Q F).image x = x ⊔ (A.zObj k (P.cut F) ⊗ᵥ A.zObj k Q).lo := by
  have t := h.mds.isQuot P F
  have u : (A.zObj k (P.cut F)).IsQuot (A.zObj k P) :=
    ⟨Cut.map_mono _ t.lo_le,congrArg (Cut.map _) t.hi_eq⟩
  rw [clip,((h.act_proj dp F).subaction k).image hx,Ivl.ampRel,proj,Cut.map_ident,
      u.wk_proj (A.bare_zObj ..),Ivl.image_ident]
  exact (u.tensor (.refl _)).clamp ((A.sub_delta ..).within.has hx)

lemma Generated.image_stitch (h : A.Generated) (dp : Apart Q P)
    {x} (hx : ((A.obj P).amp (A.zTab 1 Q F)).Has x) :
    (A.stitch P Q F).image x =
      ((A.delta 1 P Q).hi ⊓ x) ⊔ (A.zObj 1 (P.cut F) ⊗ᵥ A.zObj 1 Q).lo := by
  rw [stitch,Cut.image_seq,h.image_clip dp ((h.mds.hom_pitch ..).rel.rev.has_image _),
    h.mds.preimage_pitch P Q _ F hx]

def toll (A : Slots G ι S) (W : Chart G ι → Cut S) (P Q : Chart G ι)
    (F : MP G ι) (i : ZIdx) (y : Cut S) : ℝ :=
  (A.tri P Q ((lens G).f i) ⊓ (A.obj P).cyl (A.tab Q F i) (W P)).gap
    ((A.obj Q).cyl (A.obj (P.cut F)) y) / zMass i

lemma Generated.toll_iff (h : A.Generated) (dp : Apart Q P)
    (hw : (A.obj P).Has (W P)) {Y : ZIdx → Cut S}
    {v : Cut (zoom S 1)} (hy : v.ZRep Y) (hv : (A.zObj 1 Q).Has v) :
    Tendsto (fun i => A.toll W P Q F i (Y i)) thinU.f (𝓝 0) ↔
      (A.stitch P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) (W P)) ≤
        (A.zObj 1 Q).cyl (A.zObj 1 (P.cut F)) v := by
  have t := (A.zRep_hi_delta 1 P Q).inf ((A.zRep_zTab 1 Q F).ampSub (A.obj P) (W P))
  have u := (A.zRep_zObj 1 Q).cyl (A.zRep_zObj 1 (P.cut F)) hy
  rw [h.image_stitch dp (hw.ampSub _),sup_le_iff,Ivl.tensor_comm,
      and_iff_left (hv.cyl _).1,← Cut.gap_eq_zero,t.gap u,ZRank.cls_eq_zero_iff (t.bdd_gap u)]
  simp only [pow_one]
  rfl

lemma Generated.carried_iff_toll (h : A.Generated) (dp : Apart Q P)
    (hw : (A.obj P).Has (W P)) (hy : (A.obj Q).Has y) :
    A.Carried W P Q F y ↔ Tendsto (fun i => A.toll W P Q F i y) thinU.f (𝓝 0) := by
  rw [h.toll_iff dp hw (Cut.ZRep.std 1 y) (hy.map _),Carried]
  rw [Ivl.cyl, Cut.map_rect]; rfl

omit [Zoom]

lemma MDS.toll_eq (h : A.MDS) (hw : (A.obj P).Has (W P))
    (hy : (A.obj Q).Has y) (F i) :
    A.toll W P Q F i y =
      (A.tri Q P ((lens G).f i) ⊓
        (A.obj Q).corect (A.obj P) (A.slot Q (trim F i)) (W P)).gap
        ((A.obj Q).corect (A.obj P) y (A.slot P F)) / zMass i := by
  rw [toll, ← A.tri_dual Q P, (lens G).symm,Ivl.corect_comm _ _ _ (W P),
    Ivl.corect_eq_cyl_quot hw (h.has_slot ..),Ivl.corect_eq_cyl_quot hy (h.has_slot ..),
    h.obj_quot,h.obj_quot]; rfl

omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry] in
lemma Act.corect (d : A.Act P Q R a) (ha : A.HIso Q R a)
    (hx : (A.obj P).Has x) (sx : Supports {P.wire} x)
    (hy : (A.obj Q).Has y) (dy : Apart P y) :
    (A.auxBox P Q R a).image ((A.obj Q).corect (A.obj P) y x) =
      (A.obj R).corect (A.obj P) (a.image y) x := by
  apply ha.iso.image_corect hy hx (A.bare_obj _)
    <;> refine (Apart.of_support (apart_singleton.mpr (Chart.apart_right.mp ?_))
          (.singleton _) ((d.mob.supports_obj P).prod sx)).symm
  exacts [(d.mob.apart_obj d.dp).symm, (d.mob.apart_obj d.dr).symm, d.da.symm, dy.symm]

lemma Act.toll_eq [Infinite ι] (d : A.Act P Q R a) (ha : A.HIso Q R a)
    (hw : (A.obj P).Has (W P)) (sw : Supports {P.wire} (W P))
    (hy : (A.obj Q).Has y) (dy : Apart P y) (F i) :
    A.toll W P Q F i y = A.toll W P R F i (a.image y) := by
  have m := d.gen.mds
  have z : (A.auxBox P Q R a).Iso (A.box Q P) (A.box R P) :=
    ha.iso.wk (A.bare_obj _) d.dp' d.dr' d.da'
  rw [m.toll_eq hw hy,m.toll_eq hw (ha.iso.hom.rel.has_image _)]
  rw [← z.gap_image ((A.has_tri ..).inf ((m.has_slot ..).corect hw)) (hy.corect (m.has_slot ..)),
    z.image_inf (A.has_tri ..), d.tri_eq ha.good,
    d.corect ha hw sw (m.has_slot ..) (d.mob.apart_slot d.dp _),ha.slot,
    d.corect ha (m.has_slot ..) (d.mob.supports_slot _ _) hy dy]

lemma Mobile.toll_smul (h : A.Mobile) (g : Sym)
    (hw : g • W P = W (g • P)) (Q F i y) :
    A.toll W P Q F i y = A.toll W (g • P) (g • Q) F i (g • y) := by
  rw [toll,toll,← Cut.gap_smul g,Cut.smul_inf,h.smul_tri]
  unfold Ivl.cyl Slots.tab
  rw [Cut.smul_rect,Cut.smul_rect,hw]
  simp only [← Ivl.smul_hi, h.smul_obj]
  rfl

lemma toll_nonneg (A : Slots G ι S) (W P Q F i y) : 0 ≤ A.toll W P Q F i y :=
  div_nonneg (Cut.gap_nonneg ..) (zMass_pos i).le

lemma Generated.toll_le (h : A.Generated) (dq : Apart P Q)
    (hx : (A.obj Q).Has x) (hy : (A.obj Q).Has y)
    (dx : Apart P x) (dy : Apart P y) (W F i) :
    A.toll W P Q F i x ≤ A.toll W P Q F i y +
      (max (P.width - F.mass) 0 / zMass i) * dist x y := by
  have g := Ivl.gap_cyl hy hx (A.bare_obj (P.cut F))
    (h.mobile.apart_obj (h.mobile.apart_obj ((Chart.cut_apart F).mpr dq).symm).symm)
    (h.mobile.apart_obj ((Chart.cut_apart F).mpr dy).symm).symm
    (h.mobile.apart_obj ((Chart.cut_apart F).mpr dx).symm).symm
  rw [h.mds.rk_obj,Chart.width_cut] at g
  rw [toll,toll,div_mul_eq_mul_div,← add_div]
  apply div_le_div_of_nonneg_right _ (zMass_pos i).le
  apply le_trans (Cut.gap_triangle ..) (add_le_add le_rfl _)
  rw [g,mul_comm,dist_comm]
  exact mul_le_mul_of_nonneg_left (Cut.gap_le_dist ..) (le_max_right ..)

lemma Mobile.toll_submod (h : A.Mobile) (dq : Apart P Q)
    (hx : (A.obj Q).Has x) (hy : (A.obj Q).Has y)
    (dx : Apart P x) (dy : Apart P y) (W F i) :
    A.toll W P Q F i (x ⊔ y) + A.toll W P Q F i (x ⊓ y) ≤
    A.toll W P Q F i x + A.toll W P Q F i y := by
  have b := A.bare_obj (P.cut F)
  have t := h.apart_obj (h.apart_obj ((Chart.cut_apart F).mpr dq).symm).symm
  have u := (h.apart_obj ((Chart.cut_apart F).mpr dx).symm).symm
  have v := (h.apart_obj ((Chart.cut_apart F).mpr dy).symm).symm
  unfold toll
  rw [Ivl.cyl_sup _ b u v,Ivl.cyl_inf hx hy b t u v,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (zMass_pos i).le
  apply le_trans _ (Cut.gap_sup_add_gap_inf ..)
  rw [sup_idem,inf_idem]

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
