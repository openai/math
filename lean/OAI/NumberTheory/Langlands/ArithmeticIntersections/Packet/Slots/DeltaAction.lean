module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DeltaSymmetry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpRules
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.Subaction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutInterchange

/-!
# Horizontal seam action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable (k : ℕ)

lemma sub_delta (A : Slots G ι S) (k : ℕ) (P Q) :
    (A.delta k P Q).IsSub ((A.obj P).amp (A.zObj k Q)) :=
  ⟨A.lo_delta ..,(A.has_delta ..).2⟩

namespace Act

variable (h : A.Act Q P R a)
include h

lemma subaction :
    Cut.Subaction (A.delta k P Q) (A.delta k R Q)
      ((A.obj P).amp (A.zObj k Q)) ((A.obj R).amp (A.zObj k Q))
      (A.deltaAct k P Q R a) ((A.obj P).ampRel (A.obj R) (A.zObj k Q) a) := by
  have hom := h.hom.map (zStd k)
  unfold auxBox box at hom
  rw [Cut.map_wk,Ivl.map_tensor,Ivl.map_tensor] at hom
  apply hom.subaction (A.sub_delta ..) (A.sub_delta ..)
  have z := (A.zRep_zObj k Q).ampRel (A.obj P) (A.obj R) a
  exact (z.image (A.zRep_hi_delta ..)).le (A.zRep_hi_delta ..) (.of_forall fun _ => h.tri_le _)

lemma epic (g : A.Good P R a) :
    (A.deltaAct k P Q R a).Epic (A.delta k P Q) (A.delta k R Q) := by
  apply (h.subaction k).epic
  have z := (A.zRep_zObj k Q).ampRel (A.obj P) (A.obj R) a
  exact (z.image (A.zRep_hi_delta ..)).eq (A.zRep_hi_delta ..) (.of_forall fun _ => h.tri_eq g _)

end Act

/-- An external bare passive factor supported on the stated wire. -/
structure Coat {k : ℕ} (Q : Chart G ι) (c : Ivl (zoom S k)) : Prop where
  bare : c.Bare
  supports : Supports {Q.wire} c

namespace Coat

omit [ZoomGeometry] [T2Space G] [SecondCountableTopology G]

variable {k} {c : Ivl (zoom S k)} (w : Coat Q c)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma apart {α : Type*} [MulAction Sym α] {x : α} (w : Coat Q c) (d : Apart Q x) : Apart c x :=
  d.symm.imp (fun g e => w.supports g (by simpa using congrArg Chart.wire e)) |>.symm

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma ok (w : Coat Q c) (m : A.Mobile) (d : Apart Q P) : (A.obj P).AmpOK c :=
  ⟨w.bare,m.apart_obj (w.apart d)⟩

include w

lemma hom (h : A.Act Q P R a) :
    ((A.obj P).ampRel (A.obj R) c a).Hom ((A.obj P).amp c) ((A.obj R).amp c) :=
  (w.ok h.mob h.dp).hom (w.ok h.mob h.dr) (w.apart h.da) h.horiz.hom

lemma image (h : A.Act Q P R a) {x} (hx : (A.obj P).Has x) (dx : Apart Q x) :
    ((A.obj P).ampRel (A.obj R) c a).image ((A.obj P).ampSub c x) =
      (A.obj R).ampSub c (a.image x) :=
  (w.ok h.mob h.dp).image (w.ok h.mob h.dr) (w.apart h.da) h.horiz.hom.rel hx (w.apart dx)

lemma preimage (h : A.Act Q P R a) {x} (hx : (A.obj R).Has x) (dx : Apart Q x) :
    ((A.obj P).ampRel (A.obj R) c a).rev.image ((A.obj R).ampSub c x) =
      (A.obj P).ampSub c (a.rev.image x) :=
  (w.ok h.mob h.dp).preimage (w.ok h.mob h.dr) (w.apart h.da) h.horiz.hom.rel hx (w.apart dx)

lemma ker (h : A.Act Q P R a) :
    ((A.obj P).ampRel (A.obj R) c a).ker = (A.obj P).ampSub c a.ker :=
  (w.ok h.mob h.dp).ker (w.ok h.mob h.dr) (w.apart h.da) h.horiz.hom.rel

lemma seq (h : A.Act Q P R a) (g : A.Act Q R T b) :
    (A.obj P).ampRel (A.obj T) c (a ≫ₖ b) =
    (A.obj P).ampRel (A.obj R) c a ≫ₖ (A.obj R).ampRel (A.obj T) c b :=
  (w.ok h.mob h.dp).seq (w.ok h.mob h.dr) (w.apart h.da) (w.ok h.mob g.dr) (w.apart g.da)
    h.horiz.hom.rel g.horiz.hom.rel

end Coat

section
omit [ZoomGeometry] [T2Space G] [SecondCountableTopology G]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma Mobile.coat (m : A.Mobile) (Q) : Coat Q (A.zObj k Q) :=
  ⟨A.bare_zObj ..,(m.supports_obj Q).zStdI _⟩

lemma Mobile.tab (m : A.Mobile) (Q F) : Coat Q (A.zTab k Q F) :=
  ⟨A.bare_zTab ..,m.supports_zTab _ _ _⟩

end

lemma deltaAct_ident (A : Slots G ι S) (k : ℕ) (P Q) :
    A.deltaAct k P Q P (A.obj P).ident = (A.delta k P Q).ident := by
  rw [deltaAct,Ivl.amp_ident _ (A.bare_zObj ..),(A.sub_delta ..).within.seq_ident]

namespace Act

variable (h : A.Act Q P R a)
include h

lemma ker_deltaAct :
    (A.deltaAct k P Q R a).ker =
      (A.delta k P Q).hi ⊓ (A.obj P).ampSub (A.zObj k Q) a.ker := by
  rw [(h.subaction k).ker,(h.mob.coat ..).ker h]

lemma preimage {x} (hx : (A.obj R).Has x) (dx : Apart Q x) :
    (A.deltaAct k P Q R a).rev.image
      ((A.delta k R Q).hi ⊓ (A.obj R).ampSub (A.zObj k Q) x) =
      (A.delta k P Q).hi ⊓ (A.obj P).ampSub (A.zObj k Q) (a.rev.image x) := by
  rw [(h.subaction k).preimage_inf (hx.ampSub _),(h.mob.coat ..).preimage h hx dx]

lemma seq_deltaAct (g : A.Act Q R T b) :
    A.deltaAct k P Q T (a ≫ₖ b) = A.deltaAct k P Q R a ≫ₖ A.deltaAct k R Q T b :=
  ((h.seq g).subaction k).unique ((h.subaction k).seq (g.subaction k)) ((h.mob.coat ..).seq h g)

lemma deltaSlot_le (X) :
    (A.deltaAct k P Q R a).image (A.deltaSlot k P Q X) ≤ A.deltaSlot k R Q X := by
  conv_rhs => rw [deltaSlot_eq]
  refine le_inf ((h.subaction k).hom.rel.has_image _).2 ?_
  rw [(h.subaction k).image (A.has_deltaSlot ..),deltaSlot_eq]
  apply le_trans (Cut.image_mono le_rfl inf_le_right)
  rw [(h.mob.coat ..).image h (h.gen.mds.has_slot ..) (h.mob.apart_slot h.dp _)]
  exact Ivl.ampSub_mono _ _ (h.horiz.slot_le X)

omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry] in
lemma rev (g : A.HIso P R a) : A.Act Q R P a.rev :=
  ⟨h.gen,g.rev_horizontal,h.dr,h.dp,h.da.revK⟩

lemma iso (g : A.HIso P R a) :
    (A.deltaAct k P Q R a).Iso (A.delta k P Q) (A.delta k R Q) := by
  refine (h.subaction k).hom.rel.iso_of_inverse (T := A.deltaAct k R Q P a.rev) ?_ ?_
  · rw [← h.seq_deltaAct _ (h.rev g),g.iso.seq_rev,A.deltaAct_ident]
  · rw [← (h.rev g).seq_deltaAct _ h,g.iso.rev_seq_self,A.deltaAct_ident]

lemma iso_deltaSlot (g : A.HIso P R a) (X) :
    (A.deltaAct k P Q R a).image (A.deltaSlot k P Q X) = A.deltaSlot k R Q X := by
  refine le_antisymm (h.deltaSlot_le ..) ?_
  apply le_trans _ (Cut.image_mono le_rfl ((h.rev g).deltaSlot_le ..))
  rw [← Cut.image_seq,← (h.rev g).seq_deltaAct _ h,g.iso.rev_seq_self,A.deltaAct_ident,
    (A.has_deltaSlot ..).image_ident]

lemma subaction' :
    Cut.Subaction (A.delta k Q P) (A.delta k Q R)
      ((A.obj Q).amp (A.zObj k P)) ((A.obj Q).amp (A.zObj k R))
      (A.deltaAct k P Q R a) ((A.obj P).ampRel (A.obj R) (A.zObj k Q) a) := by
  unfold Ivl.amp
  rw [A.delta_comm _ Q P,A.delta_comm _ Q R,Ivl.tensor_comm _ (A.zObj k P),
    Ivl.tensor_comm _ (A.zObj k R)]
  exact h.subaction k

end Act

structure Duo (A : Slots G ι S) (P R : Chart G ι) (a : Cut S) (Q T : Chart G ι) (b : Cut S) : Prop where
  gen : A.Generated
  left : A.Horizontal P R a
  right : A.Horizontal Q T b
  apart : Apart (P,R,a) (Q,T,b)

namespace Duo

variable (d : A.Duo P R a Q T b)
include d

section
omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]

lemma flip : A.Duo Q T b P R a := ⟨d.gen,d.right,d.left,d.apart.symm⟩

lemma at₁ : A.Act Q P R a :=
  let e := d.apart.fst.symm
  ⟨d.gen,d.left,e.fst,e.snd.fst,e.snd.snd⟩

lemma at₂ : A.Act T P R a :=
  let e := d.apart.snd.fst.symm
  ⟨d.gen,d.left,e.fst,e.snd.fst,e.snd.snd⟩

lemma obj : Apart (A.obj P,A.obj R,a) (A.obj Q,A.obj T,b) :=
  let m := d.gen.mobile
  let e := d.apart.symm
  let f := ((m.apart_obj e.fst).prod ((m.apart_obj e.snd.fst).prod e.snd.snd)).symm
  (m.apart_obj f.fst).prod ((m.apart_obj f.snd.fst).prod f.snd.snd)

end

lemma interchange :
    A.deltaAct k P Q R a ≫ₖ A.deltaAct k Q R T b =
    A.deltaAct k Q P T b ≫ₖ A.deltaAct k P T R a := by
  refine ((d.at₁.subaction k).seq (d.flip.at₂.subaction' k)).unique
    ((d.flip.at₁.subaction' k).seq (d.at₂.subaction k)) ?_
  have e := congrArg (Cut.map (zStd k)) (d.left.hom.interchange d.right.hom
    (A.bare_obj _) (A.bare_obj _) (A.bare_obj _) (A.bare_obj _) d.obj)
  simp only [Cut.map_seq,Cut.map_wk] at e
  exact e

end Duo
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
