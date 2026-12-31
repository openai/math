module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Prism

/-!
# Sliding across a stitch
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Ivl

variable {Γ : Type} [CommRing Γ] [LinearOrder Γ] {S : RawSpace Γ}
  {D J I I' K : Ivl S} {X Y a b : Cut S}

lemma via_step (hd : D.IsSub J) (hi : I.IsQuot J) (hi' : I'.IsQuot J)
    (hx : (I ⊗ᵥ K).Has X) (hy : (I' ⊗ᵥ K).Has Y)
    (bare : K.Bare) (dd : Apart K D) (di : Apart K I) (di' : Apart K I')
    (da : Apart K a) (db : Apart K b)
    (ea : a = D.step I) (eb : b = D.step I')
    (h : (I.wk I' (a.rev ≫ₖ b) K).image X ≤ Y) :
    X ⊓ J.cyl K D.hi ≤ Y := by
  subst a b
  have f := hd.fwd.trans hi.fwd
  have g := hd.fwd.trans hi'.fwd
  have rel := (f.tensor_left K).hom_step.rel.rev
  rw [f.hom_step.rel.rev.wk_seq g.hom_step.rel bare di dd di' da.revK db,
    Cut.image_seq, wk_rev _ _ bare, f.wk_step bare, g.wk_step bare,
    (g.tensor_left K).image_step (rel.has_image X), rev_step,
    (f.tensor_left K).image_step' hx] at h
  have l : J.hi ⊗ᵤ K.lo ≤ X := by
    rw [← hi.hi_eq]; exact le_trans le_sup_right hx.1
  rw [cyl_eq hd.within.has_hi, ← inf_sup_assoc_of_le _ l]
  refine sup_le (le_trans le_sup_left h) ?_
  rw [← hi'.hi_eq]; exact le_trans le_sup_right hy.1

lemma IsQuot.cyl_mono (hi : I'.IsQuot I) (hx : K.Has X) :
    K.cyl I X ≤ K.cyl I' X := by
  rw [cyl_eq hx, cyl_eq hx, hi.hi_eq]
  exact sup_le_sup le_rfl (Cut.tensor_mono le_rfl hi.lo_le)

end Ivl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}
variable [Zoom]

lemma MDS.zquo (h : A.MDS) (P F) :
    (A.zObj 1 (P.cut F)).IsQuot (A.zObj 1 P) :=
  ⟨Cut.map_mono _ (h.isQuot P F).lo_le, rfl⟩

variable [T2Space G] [SecondCountableTopology G] [ZoomGeometry]

lemma MDS.clip_eq (h : A.MDS) (P R F) :
    A.clip 1 P R F = (A.delta 1 P R).step (A.wing R (A.zObj 1 (P.cut F))) := by
  rw [clip, deltaAct, proj, Ivl.ampRel, Cut.map_ident,
    (h.zquo P F).wk_proj (A.bare_zObj ..), Ivl.tensor_comm]
  rfl

lemma Prism.slide [Infinite ι] (h : A.Prism P R F)
    (pq : Apart P Q) (rq : Apart R Q) (f) :
    A.raised P Q (A.zObj 1 R) (A.tri P Q f) ⊓
      (A.wing P (A.zObj 1 R)).cyl (A.zObj 1 Q) (A.delta 1 P R).hi ≤
    A.raised R Q (A.zObj 1 (P.cut F)) (A.tri R Q f) := by
  have t : (A.zTab 1 R F).IsQuot (A.zObj 1 R) := h.mds.quot_tab ..
  have u : A.raised P Q (A.zObj 1 R) (A.tri P Q f) ≤
      A.raised P Q (A.zTab 1 R F) (A.tri P Q f) :=
    t.cyl_mono ((A.has_tri ..).map _)
  have q : (A.wing R (A.zObj 1 (P.cut F))).IsQuot (A.wing P (A.zObj 1 R)) := by
    rw [wing, Ivl.amp, Ivl.tensor_comm]
    exact (h.mds.zquo ..).tensor (.refl _)
  apply le_trans (inf_le_inf u le_rfl)
  have g := h.ferry pq rq
  have dp := (h.mobile.dzo pq).symm
  have dr := (h.mobile.dzo rq).symm
  exact Ivl.via_step (A.sub_delta ..) ((Ivl.IsQuot.refl _).tensor t) q
    (g.src.has (A.has_tri ..)) (g.tgt.has (A.has_tri ..)) (A.bare_zObj ..)
    (Apart.delta h.mobile _ dp dr) g.src.dzw g.tgt.dzw
    (Apart.pitch h.mobile _ dp dr _) (Apart.clip h.mobile _ dp dr _)
    (h.mds.pitch_eq ..) (h.mds.clip_eq ..) (g.carries f)

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
