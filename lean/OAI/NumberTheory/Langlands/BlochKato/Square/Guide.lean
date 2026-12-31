module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Tow
public import OAI.NumberTheory.Langlands.BlochKato.Square.SeamProjection
public import OAI.NumberTheory.Langlands.SeamTheory

/-!
# Gauge comparison for internal shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {F F' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}

abbrev boosted (A : Slots G ι S) (P Q : Post G ι) (F : Packets G ι) :=
  (P.box A).amp (zTab A Q F)

abbrev boost (A : Slots G ι S) (P Q : Post G ι) (F : Packets G ι) :=
  (P.box A).ampSub (zTab A Q F)

theorem Couple.amp (h : Couple P Q) :
    (P.box A).AmpOK (zTab A Q F) := ampOK_tab bs h.apart _

theorem tab_lo_has : (zBox A Q).Has (zTab A Q F).lo :=
  (quot_zTab Q bs F).within.has_lo

theorem boost_corect {x} (hx : (P.box A).Has x) :
    boost A P Q F x = (zBox A P).corect (zBox A Q) (std x) (zTab A Q F).lo := by
  have e : (zBox A Q).quot (zTab A Q F).lo = zTab A Q F :=
    Ivl.ext tab_lo_has.quot_lo (quot_zTab Q bs F).hi_eq.symm
  rw [Ivl.corect_eq_cyl_quot (hx.map _) tab_lo_has,e]

theorem boost_has {x} (hx : (P.box A).Has x) :
    (boosted A P Q F).Has (boost A P Q F x) := hx.ampSub _

theorem Couple.laws (h : Couple P Q) : SeamLaws A P Q :=
  bs.seamLaws h.apart h.pl h.pr


namespace Guide

open Langlands

def stitcher (_h : Guide Q A F P R a) : Cut (zoom S 2) :=
  (pitch A P Q F).rev ≫ₖ deltaAct A P Q R a

variable (h : Guide Q A F P R a)
include h

theorem inside : Inside h.stitcher :=
  (((h.src.left.prod h.src.right).prod h.dst.left).prod h.inner).imp (by
    intro g e
    simp only [Prod.smul_mk,Prod.mk.injEq] at e
    rw [stitcher,Cut.smul_seq,Cut.smul_rev,smul_pitch bs h.src.apart,
      smul_deltaAct bs h.src.apart,e.1.1.1,e.1.1.2,e.1.2,e.2])

private theorem literal_row : Row Q A P (P.cut F) (P.proj A F) :=
  let d := h.src.apart.symm.cutP F
  ⟨P.epic_proj bs F,h.src.apart,d.symm,(d.boxP bs).identK.symm⟩

theorem junction : Cut.Junction (delta A P Q) (boosted A P Q F) (delta A R Q)
    (pitch A P Q F) (deltaAct A P Q R a) := by
  obtain ⟨p,t,k,u,e⟩ := h.literal
  rw [← e, h.literal_row.act_seq k]
  exact junction_iso ((h.src.laws (A:=A)).stitch h.wt p).junction (k.iso u)

theorem epic : (deltaAct A P Q R a).Epic (delta A P Q) (delta A R Q) :=
  h.junction.right

theorem iso : h.stitcher.Iso (boosted A P Q F) (delta A R Q) := h.junction.iso

theorem slot_stitch (i) {U : MP G ι} (hu : U.mass < R.w i) :
    h.stitcher.image (boost A P Q F (P.slot A i U)) = deltaSlot A R Q i U := by
  obtain ⟨p,t,k,u,e⟩ := h.literal
  rw [← h.cut_width] at hu
  rw [stitcher,← e,h.literal_row.act_seq k, ← Cut.seq_assoc,Cut.image_seq]
  rw [show ((pitch A P Q F).rev ≫ₖ deltaAct A P Q (P.cut F) (P.proj A F)) =
    stitch A P Q F from rfl,
    ((h.src.laws (A:=A)).stitch h.wt p).slot i hu,k.slot_image u]

theorem pre_stitch_flap {x} (hx : (P.box A).Has x) :
    (deltaAct A P Q R a).rev.image (h.stitcher.image (boost A P Q F x)) =
      flap A P Q (std x) (zTab A Q F).lo := by
  rw [stitcher,pre_stitch h.junction (boost_has hx),
    preimage_pitch bs (boost_has hx),boost_corect hx]
  rfl

end Guide


theorem Couple.gap (h : Couple P Q) (hf : weight F = Q.w)
    {x y} (hx : (P.box A).Has x) (hy : (P.box A).Has y) (dx : Apart x Q) (dy : Apart y Q) :
    (boost A P Q F x).gap (boost A P Q F y) = ZRank.lead 2 (x.gap y) := by
  rw [boost,h.amp.gap hx hy (apart_zTab bs dx _).symm (apart_zTab bs dy _).symm,
    rk_zTab Q bs h.pr hf, ZRank.std_mul_lead, mul_one]

theorem Couple.boost_le (h : Couple P Q) (hf : weight F = Q.w)
    {x y} (hx : (P.box A).Has x) (hy : (P.box A).Has y) (dx : Apart x Q) (dy : Apart y Q) :
    boost A P Q F x ≤ boost A P Q F y ↔ x ≤ y := by
  rw [← Cut.gap_eq_zero,h.gap hf hx hy dx dy,← Cut.gap_eq_zero]
  simp

theorem Guide.gutter_eq (h : Guide Q A F P R a)
    {y} (hy : (R.box A).Has y) (dy : Apart y Q) :
    flap A R Q (std y) (zTab A Q F).lo = h.stitcher.image (boost A P Q F (a.rev.image y)) := by
  apply (pre_inj h.epic (has_flap (hy.map _) tab_lo_has) (h.iso.rel.has_image _)).mp
  rw [h.row.pre_flap (hy.map _) tab_lo_has (apart_zTab bs h.src.apart _).loK
    (apart_zTab bs h.dst.apart _).loK (apart_zTab bs h.fresh _).loK dy.symm.std.symm,
    std_pre,h.pre_stitch_flap (h.rel.rev.has_image y)]

/-- The gauge flap tests a row slot after applying the stitcher. -/
theorem Guide.gutter (h : Guide Q A F P R a)
    {x y} (hx : (P.box A).Has x) (hy : (R.box A).Has y) (dx : Apart x Q) (dy : Apart y Q) :
    h.stitcher.image (boost A P Q F x) ≤ flap A R Q (std y) (zTab A Q F).lo ↔
      x ≤ a.rev.image y := by
  have k := h.rel.rev.has_image y
  rw [h.gutter_eq hy dy,
    ← Cut.gap_eq_zero,h.iso.gap_image (boost_has hx) (boost_has k),Cut.gap_eq_zero,
    h.src.boost_le h.wt hx k dx (h.fresh.symm.revK.imageK dy.symm).symm]

end OAI.NumberTheory.Langlands.BlochKato.Square
