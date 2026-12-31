module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Port
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Diagram
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.HorizontalSmul
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Horizontal extension via comparison and replay
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Pointwise

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}

variable {P Q R R' : Chart G ι} {F F' : MP G ι}
variable {T : Chart G ι} {F'' : MP G ι}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]

/-- The amplification-level lift across possibly different gauge trims. -/
def rise (A : Slots G ι S) (R P : Chart G ι) (F : MP G ι) (Q : Chart G ι) (F' : MP G ι)
    (a : Cut S) : Cut (zoom S 1) :=
  A.stitch P R F ≫ₖ (A.deltaAct 1 (P.cut F) R (Q.cut F') a ≫ₖ (A.stitch Q R F').rev)

structure Berth (A : Slots G ι S) (P R : Chart G ι) (F : MP G ι)
    : Prop extends A.Port P R F where
  lt : F.mass < P.width

/-- Properties of `rise` needed for extension. -/
structure RiseLaws (A : Slots G ι S) : Prop where
  hom {P Q R F F' a} (p : A.Berth P R F) (q : A.Berth Q R F')
    (ha : A.Horizontal (P.cut F) (Q.cut F') a) (hd : Apart a R) :
    (A.rise R P F Q F' a).Hom p.side.up q.side.up
  iso {P Q R F F' a} (p : A.Berth P R F) (q : A.Berth Q R F')
    (ha : A.HIso (P.cut F) (Q.cut F') a) (hd : Apart a R) :
    (A.rise R P F Q F' a).Iso p.side.up q.side.up
  slot {P Q R F F' a} (p : A.Berth P R F) (q : A.Berth Q R F')
    (ha : A.Horizontal (P.cut F) (Q.cut F') a) (hd : Apart a R)
    (X : MP G ι) (hx : X.mass < min (P.cut F).width (Q.cut F').width) :
    (A.rise R P F Q F' a).image (p.upSlot X) ≤ q.upSlot X
  seq {P Q T R F F' F'' a b} (p : A.Berth P R F) (q : A.Berth Q R F')
    (t : A.Berth T R F'')
    (ha : A.Horizontal (P.cut F) (Q.cut F') a) (had : Apart a R)
    (hb : A.Horizontal (Q.cut F') (T.cut F'') b) (hbd : Apart b R) :
    A.rise R P F Q F' a ≫ₖ A.rise R Q F' T F'' b = A.rise R P F T F'' (a ≫ₖ b)
  proj {P Q R F a} (p : A.Berth P R F) (q : A.Berth Q R F)
    (ha : A.Horizontal (P.cut F) (Q.cut F) a) (hd : Apart a R) :
    A.rise R P F Q F a ≫ₖ
      (A.obj Q).ampRel (A.obj (Q.cut F)) (A.zTab 1 R F) (A.proj Q F) =
    (A.obj P).ampRel (A.obj (P.cut F)) (A.zTab 1 R F) (A.proj P F) ≫ₖ
      (A.obj (P.cut F)).ampRel (A.obj (Q.cut F)) (A.zTab 1 R F) a

section
omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry]

omit [Zoom] in
lemma Berth.cut_pos (p : A.Berth P R F) : 0 < (P.cut F).width := by
  rw [Chart.width_cut]; exact sub_pos.mpr p.lt

omit [Zoom] in
lemma Port.cut (p : A.Port P R F) (X) : A.Port (P.cut X) R F :=
  ⟨p.toStations,p.ne,p.pos,p.eqn⟩

omit [Zoom] in
lemma Port.apart_res (q : A.Port Q R F) {a : Cut S} (ha : Apart a R) :
    Apart (A.res Q F a) R :=
  (ha.symm.seqK (q.mobile.apart_proj (Chart.apart_iff.mpr q.ne.symm) F)).symm

lemma Port.ev_proj [Replay S 1] (p : A.Port P R F) (l : PlayFilter S) (X) :
    ∀ᶠ z in l.f, z.ReRel p.side (p.cut X).side
      ((A.obj P).ampRel (A.obj (P.cut X)) (A.zTab 1 R F) (A.proj P X)) (A.proj P X) :=
  p.ev_rel (p.cut X) l (p.mds.horizontal_proj ..).hom.rel
    (p.mobile.apart_proj (Chart.apart_iff.mpr p.ne.symm) X).symm

end

namespace RiseLaws

variable [Replay S 1] [Infinite ι]
variable (h : A.RiseLaws) (p : A.Berth P R F) {a : Cut S}
include h

lemma ev_res (q : A.Berth Q R F) (l : PlayFilter S)
    (ha : A.Horizontal (P.cut F) (Q.cut F) a) (hd : Apart a R) :
    ∀ᶠ z in l.f, ∃ b, z.ReRel p.side q.side (A.rise R P F Q F a) b ∧
      A.Horizontal P Q b ∧ A.res Q F b = a := by
  filter_upwards [
    p.ev_horizontal q.toPort l (h.hom p q ha hd) (lt_min p.cut_pos q.cut_pos) (h.slot p q ha hd),
    p.ev_proj l F,q.ev_proj l F,(p.cut F).ev_rel (q.cut F) l ha.hom.rel hd]
      with z hz hp hq hr
  obtain ⟨b,hz,hb⟩ := hz
  refine ⟨_,hz,hb,p.mds.res_of_sq hb ha ?_⟩
  exact ((hz.seq hq).eq_iff (hp.seq hr)).mp (h.proj p q ha hd)

include p in
/-- Rising after restriction is exactly passive amplification.
Use replay and uniqueness of lifts to see this. -/
lemma rise_res (q : A.Berth Q R F)
    (ha : A.Horizontal P Q a) (hd : Apart a R) :
    A.rise R P F Q F (A.res Q F a) =
      (A.obj P).ampRel (A.obj Q) (A.zTab 1 R F) a := by
  obtain ⟨_,⟨b,hb,hb',e⟩,ha'⟩ :=
    ((h.ev_res p q p.sat.play (ha.res p.mds F) (q.apart_res hd)).and
      (p.ev_rel q.toPort _ ha.hom.rel hd)).exists
  exact (hb.eq_iff ha').mpr (p.mds.res_inj hb' ha q.lt e)

lemma ev_rise_res (q : A.Berth Q R F) (l : PlayFilter S)
    (ha : A.Horizontal P Q a) (hd : Apart a R) :
    ∀ᶠ z in l.f, z.ReRel p.side q.side (A.rise R P F Q F (A.res Q F a)) a := by
  rw [h.rise_res p q ha hd]
  exact p.ev_rel q.toPort l ha.hom.rel hd

lemma lift (w : A.Stations) (hp : F.mass < P.width) (hq : F.mass < Q.width)
    (ha : A.Horizontal (P.cut F) (Q.cut F) a) :
    ∃ b, A.Horizontal P Q b ∧ A.res Q F b = a := by
  rcases (MP.mass_nonneg F).eq_or_lt with e | e
  · exact w.mds.lift_null e.symm ha
  obtain ⟨R,hr,hd⟩ :=
    (P.supported.prod (Q.supported.prod a.supported)).external G ι F.mass
  have p : A.Berth P R F :=
    ⟨⟨w,Chart.apart_iff.mp hd.fst.symm,hr.symm ▸ e,hr.symm⟩,hp⟩
  have q : A.Berth Q R F :=
    ⟨⟨w,Chart.apart_iff.mp hd.snd.fst.symm,p.pos,hr.symm⟩,hq⟩
  obtain ⟨_,b,-,hb⟩ := (h.ev_res p q w.sat.play ha hd.snd.snd.symm).exists
  exact ⟨_,hb⟩

variable {V E : Type} [Countable V] [Countable E]
variable {s t : E → V} {d d' : A.Diagram s t}

lemma reflects_at
    (p : ∀ i, A.Berth (d.pt i) R F)
    (q : ∀ i, A.Berth (d'.pt i) R F')
    {u : V → Cut S}
    (hu : ∀ i, A.HIso ((d.pt i).cut F) ((d'.pt i).cut F') (u i))
    (sq : ∀ e, A.res (d.pt (t e)) F (d.edge e) ≫ₖ u (t e) =
      u (s e) ≫ₖ A.res (d'.pt (t e)) F' (d'.edge e))
    (hd : ∀ i, Apart (u i) R)
    (hl : ∀ e, Apart (d.edge e) R)
    (hr : ∀ e, Apart (d'.edge e) R)
    (l : PlayFilter S) :
    d.Iso d' := by
  obtain ⟨z,hiso,hleft,hright⟩ :=
    ((eventually_countable_forall.mpr fun i =>
      (p i).ev_hiso (q i).toPort l
        (h.iso (p i) (q i) (hu i) (hd i)) (lt_min (p i).cut_pos (q i).cut_pos)
        (h.slot (p i) (q i) (hu i).horizontal (hd i))).and
      ((eventually_countable_forall.mpr fun e =>
        h.ev_rise_res (p _) (p _) l (d.hz e) (hl e)).and
       (eventually_countable_forall.mpr fun e =>
        h.ev_rise_res (q _) (q _) l (d'.hz e) (hr e)))).exists
  choose b hb hiso using hiso
  refine ⟨b,hiso,fun e => ?_⟩
  apply (((hleft e).seq (hb _)).eq_iff ((hb _).seq (hright e))).mp
  rw [h.seq (p _) (p _) (q _)
        ((d.hz e).res (p (s e)).mds F) ((p _).apart_res (hl e))
        (hu _).horizontal (hd _),
      h.seq (p _) (q _) (q _)
        (hu _).horizontal (hd _)
        ((d'.hz e).res (q (s e)).mds F') ((q _).apart_res (hr e)),
      sq]

open Cardinal in
lemma reflects (w : A.Stations) (he : F.mass = F'.mass)
    (hp : ∀ i, F.mass < (d.pt i).width)
    (hq : ∀ i, F'.mass < (d'.pt i).width)
    (hu : (d.res w.mds F).Iso (d'.res w.mds F')) : d.Iso d' := by
  rcases (MP.mass_nonneg F).eq_or_lt with e | e
  · exact (w.mds.diagram_null d e.symm).trans
      (hu.trans (w.mds.diagram_null d' (he.symm.trans e.symm)).symm)
  obtain ⟨u,hu,sq⟩ := hu
  have cv := (mk_le_aleph0 (α := V)).trans aleph0_le_continuum
  have ce := (mk_le_aleph0 (α := E)).trans aleph0_le_continuum
  have hd (d : A.Diagram s t) : Supported (d.pt,d.edge) :=
    .prod ((supported_pi cv).mpr fun _ => Chart.supported _)
      ((supported_pi ce).mpr fun _ => Cut.supported _)
  have hsu : Supported u := (supported_pi cv).mpr fun _ => Cut.supported _
  obtain ⟨R,hr,hR⟩ := (hsu.prod ((hd d).prod (hd d'))).external G ι F.mass
  have pos : 0 < R.width := hr.symm ▸ e
  exact h.reflects_at
    (fun i => ⟨⟨w,Chart.apart_iff.mp (hR.snd.fst.fst.apply i).symm,pos,hr.symm⟩,hp i⟩)
    (fun i => ⟨⟨w,Chart.apart_iff.mp (hR.snd.snd.fst.apply i).symm,pos,(hr.trans he).symm⟩,hq i⟩)
    hu sq
    (fun _ => (hR.fst.apply _).symm)
    (fun _ => (hR.snd.fst.snd.apply _).symm)
    (fun _ => (hR.snd.snd.snd.apply _).symm)
    w.sat.play

lemma extends_all [DeltaTheory] (w : A.Stations) : A.Extends where
  mds := w.mds
  exists_iso := w.exists_iso
  lift := h.lift w
  reflects := h.reflects w

end RiseLaws

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
