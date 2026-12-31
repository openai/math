module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Arm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Collapse

/-!
# Passive passengers and unit ferry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology


namespace Cut

variable {Γ : Type} [CommRing Γ] [LinearOrder Γ] {S : RawSpace Γ}
  {I J K : Ivl S} {X a : Cut S}

lemma Hom.wk_cyl (ha : a.Hom I J) (hx : K.Has X) (bare : K.Bare)
    (di : Apart (K,X) I) (dj : Apart (K,X) J) (da : Apart (K,X) a) :
    (I.wk J a K).image (K.cyl I X) = J.rect K (a.image I.hi) X := by
  rw [← Ivl.rect_hi_left]
  exact ha.image_rect I.has_hi hx bare di dj da di.hiK

lemma Hom.wk_cyl_le (ha : a.Hom I J) (hx : K.Has X) (bare : K.Bare)
    (di : Apart (K,X) I) (dj : Apart (K,X) J) (da : Apart (K,X) a) :
    (I.wk J a K).image (K.cyl I X) ≤ K.cyl J X := by
  rw [ha.wk_cyl hx bare di dj da, ← Ivl.rect_hi_left]
  exact Ivl.rect_mono _ _ (ha.rel.has_image _).2 le_rfl

lemma Epic.wk_cyl (ha : a.Epic I J) (hx : K.Has X) (bare : K.Bare)
    (di : Apart (K,X) I) (dj : Apart (K,X) J) (da : Apart (K,X) a) :
    (I.wk J a K).image (K.cyl I X) = K.cyl J X := by
  rw [ha.hom.wk_cyl hx bare di dj da, ha.image_hi, Ivl.rect_hi_left]

end Cut

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

variable [Zoom] {B C : Ivl (zoom S 1)}

variable {a : Cut (zoom S 1)}

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma wing_comm (A : Slots G ι S) (P : Chart G ι) (B : Ivl (zoom S 1)) :
    A.wing P B = B ⊗ᵥ A.zObj 1 P :=
  Ivl.tensor_comm ..

lemma Ferry.passive (h : A.Arm P Q B) (k : A.Arm P Q C)
    (ha : a.Hom B C) (dp : Apart P a) (dq : Apart Q a) :
    A.Ferry Q P B P C (B.wk C a (A.zObj 1 P)) := by
  have m := h.mobile
  have p := A.bare_zObj 1 P
  have q := A.bare_zObj 1 Q
  have i := (m.dzo h.bp).symm
  have j := (m.dzo k.bp).symm
  have r := (m.dzo dp.symm).symm
  refine ⟨h,k,h.bq.symm.wkK k.bq.symm dq (m.dzo h.pq.symm), ha.wk' p i j r, fun f => ?_⟩
  have b : (A.box P Q).Bare := (A.bare_obj _).tensor (A.bare_obj _)
  have e : (A.box P Q).map (zStd 1) = A.zObj 1 P ⊗ᵥ A.zObj 1 Q := Ivl.map_tensor ..
  rw [wing_comm, wing_comm, ha.rel.wk_wk p q i j r
    (m.dzo h.bq).symm (m.dzo k.bq).symm (m.dzo dq.symm).symm h.dzpq, ← e]
  exact ha.wk_cyl_le ((A.has_tri ..).map _) (b.map _)
    (h.ok.d.prod (h.dtri _).stdCut).symm (k.ok.d.prod (k.dtri _).stdCut).symm
    ((Apart.box m dp.symm dq.symm).stdIvl.prod (Apart.tri m dp.symm dq.symm _).stdCut).symm

lemma Arm.unit (g : A.Generated) (pq : Apart P Q) : A.Arm P Q Ivl.unit :=
  ⟨g,pq,P.supported.apart_unitI.symm,Q.supported.apart_unitI.symm, Ivl.bare_unit⟩

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma wing_unit (A : Slots G ι S) (P) :
    A.wing P Ivl.unit = A.zObj 1 P :=
  Ivl.tensor_unit _

lemma raised_unit (A : Slots G ι S) (P Q f) :
    A.raised P Q Ivl.unit (A.tri P Q f) = (A.tri P Q f).map (zStd 1) :=
  Ivl.cyl_unit ((A.has_tri ..).map _)

lemma Ferry.carry_unit (h : A.Ferry Q P Ivl.unit R Ivl.unit a) (f) :
    ((A.zObj 1 P).wk (A.zObj 1 R) a (A.zObj 1 Q)).image ((A.tri P Q f).map (zStd 1)) ≤
      (A.tri R Q f).map (zStd 1) := by
  have := h.carries f
  rwa [wing_unit, wing_unit, raised_unit, raised_unit] at this

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
