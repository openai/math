module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Horizontal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare

/-!
# Horizontal arrow basics
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : PP Mat} {A : Slots G ι S}
variable {P Q R : Chart G ι} {a b c : Cut S}

lemma Horizontal.seq (ha : A.Horizontal P Q a) (hb : A.Horizontal Q R b) :
    A.Horizontal P R (a ≫ₖ b) where
  hom := ha.hom.seq hb.hom
  slot_le X := by
    rw [Cut.image_seq]
    exact (Cut.image_mono_right (ha.slot_le X)).trans (hb.slot_le X)

lemma Horizontal.has_target (ha : A.Horizontal P Q a) (X) :
    (A.obj Q).Has (A.slot Q X) :=
  ⟨(ha.hom.rel.has_image _).1.trans (ha.slot_le X), A.slot_le ..⟩

variable {i : ι}

lemma OntoAt.seq (ha : A.OntoAt P Q a i) (hb : A.OntoAt Q R b i) :
    A.OntoAt P R (a ≫ₖ b) i :=
  fun f => by rw [Cut.image_seq, ha f, hb f]

lemma OntoAt.right (hc : A.OntoAt P R (a ≫ₖ b) i)
    (ha : A.Horizontal P Q a) (hb : A.Horizontal Q R b) :
    A.OntoAt Q R b i := by
  intro f
  refine le_antisymm (hb.slot_le _) ?_
  rw [← hc f, Cut.image_seq]
  exact Cut.image_mono_right (ha.slot_le _)

lemma Good.hom (h : A.Good P Q a) : a.Hom (A.obj P) (A.obj Q) :=
  h.horizontal.hom

lemma Good.right (hc : A.Good P R (a ≫ₖ b))
    (ha : A.Horizontal P Q a) (hb : A.Horizontal Q R b) :
    A.Good Q R b :=
  ⟨hb, hc.infinite.mono fun _ hi => OntoAt.right hi ha hb⟩

lemma hiso_ident_of_has (h : ∀ X, (A.obj P).Has (A.slot P X)) :
    A.HIso P P (A.obj P).ident := by
  have hi : A.Horizontal P P (A.obj P).ident :=
    ⟨(A.obj P).hom_ident, fun X => (h X).image_ident.le⟩
  exact ⟨hi, by rwa [Ivl.rev_ident]⟩

namespace HIso

variable (h : A.HIso P Q a)
include h

lemma hom : a.Hom (A.obj P) (A.obj Q) := h.horizontal.hom

lemma iso : a.Iso (A.obj P) (A.obj Q) := ⟨h.hom, h.rev_horizontal.hom⟩

lemma rev : A.HIso Q P a.rev where
  horizontal := h.rev_horizontal
  rev_horizontal := by rw [Cut.rev_rev]; exact h.horizontal

lemma seq (k : A.HIso Q R b) : A.HIso P R (a ≫ₖ b) where
  horizontal := h.horizontal.seq k.horizontal
  rev_horizontal := by rw [Cut.rev_seq]; exact k.rev_horizontal.seq h.rev_horizontal

lemma slot (X) : a.image (A.slot P X) = A.slot Q X :=
  le_antisymm (h.horizontal.slot_le X)
    ((h.iso.image_rev_image (h.horizontal.has_target X)).ge.trans
      (Cut.image_mono_right (h.rev_horizontal.slot_le X)))

lemma ontoAt (j) : A.OntoAt P Q a j :=
  fun _ => h.slot _

lemma good [Infinite ι] : A.Good P Q a :=
  ⟨h.horizontal, Set.infinite_univ.mono (fun j _ => h.ontoAt j)⟩

lemma seq_good (k : A.Good Q R b) : A.Good P R (a ≫ₖ b) :=
  ⟨h.horizontal.seq k.horizontal, k.infinite.mono fun j hj => (h.ontoAt j).seq hj⟩

end HIso

lemma Good.seq_hiso (ha : A.Good P Q a) (hb : A.HIso Q R b) :
    A.Good P R (a ≫ₖ b) :=
  ⟨ha.horizontal.seq hb.horizontal, ha.infinite.mono fun j hj => OntoAt.seq hj (hb.ontoAt j)⟩

namespace ArrowIso

variable {P' Q' P'' Q'' : Chart G ι}

lemma trans (h : A.ArrowIso P Q a P' Q' b) (k : A.ArrowIso P' Q' b P'' Q'' c) :
    A.ArrowIso P Q a P'' Q'' c := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  obtain ⟨w, z, hw, hz, k⟩ := k
  exact ⟨_, _, hu.seq hw, hv.seq hz, Cut.Sq.paste_vert h k⟩

lemma symm (h : A.ArrowIso P Q a P' Q' b)
    (ha : A.Horizontal P Q a) (hb : A.Horizontal P' Q' b) :
    A.ArrowIso P' Q' b P Q a := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  exact ⟨_, _, hu.rev, hv.rev, Cut.Sq.inv_vert h ha.hom.rel hu.iso hv.iso hb.hom.rel⟩

lemma good (h : A.ArrowIso P Q a P' Q' b)
    (ha : A.Good P Q a) (hb : A.Horizontal P' Q' b) :
    A.Good P' Q' b := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  rw [← Cut.Sq.factor_left h hu.iso.epic hb.hom.rel]
  exact hu.rev.seq_good (ha.seq_hiso hv)

end ArrowIso

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
