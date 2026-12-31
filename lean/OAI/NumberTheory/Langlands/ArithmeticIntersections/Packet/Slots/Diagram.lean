module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.LargeEpic

/-!
# Diagrams of horizontal arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {V E : Type} {s t : E → V}

/-- A directed-graph diagram of horizontal arrows. -/
structure Diagram (A : Slots G ι S) (s t : E → V) where
  pt : V → Chart G ι
  edge : E → Cut S
  hz (e : E) : A.Horizontal (pt (s e)) (pt (t e)) (edge e)

namespace Diagram

variable {d d' d'' : A.Diagram s t}

/-- Diagrams horizontally isomorphic. -/
def Iso (d d' : A.Diagram s t) : Prop :=
  ∃ u : V → Cut S, (∀ i, A.HIso (d.pt i) (d'.pt i) (u i)) ∧
    ∀ e, d.edge e ≫ₖ u (t e) = u (s e) ≫ₖ d'.edge e

lemma iso_refl (d : A.Diagram s t) (h : A.MDS) : d.Iso d :=
  ⟨_, fun _ => h.hiso_ident _, fun e =>
    (d.hz e).hom.rel.seq_ident.trans (d.hz e).hom.rel.ident_seq.symm⟩

section
omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

lemma Iso.symm (h : d.Iso d') : d'.Iso d := by
  obtain ⟨u,hu,sq⟩ := h
  exact ⟨_,fun i => (hu i).rev, fun e => Cut.Sq.inv_vert (sq e)
    (d.hz e).hom.rel (hu _).iso (hu _).iso (d'.hz e).hom.rel⟩

lemma Iso.trans (h : d.Iso d') (h' : d'.Iso d'') : d.Iso d'' := by
  obtain ⟨u,hu,sq⟩ := h
  obtain ⟨v,hv,sq'⟩ := h'
  exact ⟨_,fun i => (hu i).seq (hv i), fun e => Cut.Sq.paste_vert (sq e) (sq' e)⟩

end

/-- Restriction of a diagram by a uniform slot cut. -/
def res (d : A.Diagram s t) (h : A.MDS) (F : MP G ι) : A.Diagram s t where
  pt i := (d.pt i).cut F
  edge e := A.res (d.pt (t e)) F (d.edge e)
  hz e := (d.hz e).res h F

lemma Iso.res (k : d.Iso d') (h : A.MDS) (F : MP G ι) :
    (d.res h F).Iso (d'.res h F) := by
  obtain ⟨u,hu,sq⟩ := k
  exact ⟨_,fun i => (hu i).res h F, fun e =>
    h.res_square (d'.hz e) (hu (t e)).horizontal (sq e) F⟩

end Diagram

/-- One-edge diagram on two vertices. -/
def Horizontal.diagram {P Q a} (ha : A.Horizontal P Q a) :
    A.Diagram (fun _ : Unit => false) (fun _ => true) where
  pt i := bif i then Q else P
  edge _ := a
  hz _ := ha

namespace Horizontal

variable {P Q R T : Chart G ι} {a b : Cut S}
variable (ha : A.Horizontal P Q a) (hb : A.Horizontal R T b)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma diagram_iso : ha.diagram.Iso hb.diagram ↔ A.ArrowIso P Q a R T b :=
  ⟨fun ⟨_,hu,sq⟩ => ⟨_,_,hu false,hu true,sq ()⟩,
    fun ⟨u,v,hu,hv,sq⟩ =>
      ⟨fun i => bif i then v else u, Bool.rec hu hv,fun _ => sq⟩⟩

lemma diagram_iso_res (h : A.MDS) (F X : MP G ι) :
    (ha.diagram.res h F).Iso (hb.diagram.res h X) ↔
      A.ArrowIso (P.cut F) (Q.cut F) (A.res Q F a)
        (R.cut X) (T.cut X) (A.res T X b) :=
  ⟨fun ⟨_,hu,sq⟩ => ⟨_,_,hu false,hu true,sq ()⟩,
    fun ⟨u,v,hu,hv,sq⟩ =>
      ⟨fun i => bif i then v else u, Bool.rec hu hv,fun _ => sq⟩⟩

end Horizontal

variable {d d' : A.Diagram s t} {F X : MP G ι}

/-- Upward lift up to isomorphism. -/
lemma Extensible.diagram (h : A.Extensible)
    (hp : ∀ i, 0 < (d.pt i).width) (P : V → Chart G ι)
    (hw : ∀ i, (d.pt i).width = (P i).width - F.mass) :
    ∃ c : A.Diagram s t, c.pt = P ∧ d.Iso (c.res h.mds F) := by
  choose u hu using fun i => h.exists_iso ((hw i).trans (Chart.width_cut ..).symm)
  have hf i := sub_pos.mp ((hp i).trans_eq (hw i))
  choose a ha ea using fun e => h.lift (hf (s e)) (hf (t e)) <|
    (hu _).rev_horizontal.seq ((d.hz e).seq (hu _).horizontal)
  refine ⟨⟨P,a,ha⟩,rfl,u,hu,fun e => ?_⟩
  change _ = _ ≫ₖ A.res _ F (a e)
  rw [ea,(hu _).iso.seq_rev_assoc ((d.hz e).seq (hu _).horizontal).hom.rel]

/-- Diagram form of horizontal extension. -/
structure Extends (A : Slots G ι S) : Prop extends A.Extensible where
  reflects {V E : Type} [Countable V] [Countable E] {s t : E → V}
      {d d' : A.Diagram s t} {F X : MP G ι}
      (he : F.mass = X.mass)
      (hp : ∀ i, F.mass < (d.pt i).width) (hq : ∀ i, X.mass < (d'.pt i).width) :
    (d.res mds F).Iso (d'.res mds X) → d.Iso d'

namespace Extends

variable [Countable V] [Countable E]

lemma iso_res (h : A.Extends) (he : F.mass = X.mass)
    (hp : ∀ i, F.mass < (d.pt i).width) (hq : ∀ i, X.mass < (d'.pt i).width) :
    (d.res h.mds F).Iso (d'.res h.mds X) ↔ d.Iso d' := by
  refine ⟨h.reflects he hp hq, fun k => ?_⟩
  have hw i : ((d.res h.mds F).pt i).width = (d.pt i).width - F.mass := Chart.width_cut ..
  obtain ⟨c,ec,m⟩ := h.toExtensible.diagram (d := d.res h.mds F) (F := X)
    (fun i => by rw [hw]; exact sub_pos.mpr (hp i))
    d.pt (fun i => by rw [hw,he])
  have e := h.reflects he hp (by rw [ec,← he]; exact hp) m
  exact m.trans ((e.symm.trans k).res h.mds X)

/-- Translation of one-edge diagrams. -/
lemma res_arrowIso (h : A.Extends) {P Q R T : Chart G ι} {a b}
    (ha : A.Horizontal P Q a) (hb : A.Horizontal R T b)
    (he : F.mass = X.mass)
    (hp : F.mass < P.width) (hq : F.mass < Q.width)
    (hr : X.mass < R.width) (ht : X.mass < T.width) :
    A.ArrowIso (P.cut F) (Q.cut F) (A.res Q F a)
        (R.cut X) (T.cut X) (A.res T X b) ↔
      A.ArrowIso P Q a R T b := by
  rw [← ha.diagram_iso hb, ← ha.diagram_iso_res hb h.mds]
  exact h.iso_res he (Bool.rec hp hq) (Bool.rec hr ht)

end Extends

lemma arrowLaws [Infinite ι] (H : A.Scene → A.Extends) : A.ArrowLaws where
  res_bij h _ _ _ := (H h).toExtensible.res_bij
  res_arrowIso h _ _ _ _ _ _ ha hb _ _ := (H h).res_arrowIso ha hb
  countable h := (H h).toExtensible.countable

namespace MDS

variable (h : A.MDS) {P Q : Chart G ι} {a b : Cut S}
include h

lemma res_of_sq (ha : A.Horizontal P Q a) (hb : A.Horizontal (P.cut F) (Q.cut F) b)
    (sq : a ≫ₖ A.proj Q F = A.proj P F ≫ₖ b) :
    A.res Q F a = b :=
  (h.epic_proj ..).cancel (ha.res h F).hom.rel hb.hom.rel ((ha.proj_res h F).trans sq)

variable [Infinite ι]

lemma hiso_proj (P) (hf : F.mass = 0) : A.HIso P (P.cut F) (A.proj P F) :=
  (h.good_proj P F).hiso h (by rw [Chart.width_cut, hf, sub_zero])

lemma diagram_null (d : A.Diagram s t) (hf : F.mass = 0) : d.Iso (d.res h F) :=
  ⟨_,fun _ => h.hiso_proj _ hf,fun e => ((d.hz e).proj_res h F).symm⟩

lemma lift_null (hf : F.mass = 0) (hb : A.Horizontal (P.cut F) (Q.cut F) b) :
    ∃ a, A.Horizontal P Q a ∧ A.res Q F a = b := by
  have hb' := (h.horizontal_proj P F).seq hb
  have ha := hb'.seq (h.hiso_proj Q hf).rev_horizontal
  exact ⟨_,ha,h.res_of_sq ha hb (by
    rw [Cut.seq_assoc,(h.epic_proj ..).rev_seq_self,hb'.hom.rel.seq_ident])⟩

end MDS

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
