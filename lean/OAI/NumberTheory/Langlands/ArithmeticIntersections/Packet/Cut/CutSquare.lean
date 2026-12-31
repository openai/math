module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutHom

/-!
# Epimorphisms, commutative squares and junctions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Cut

variable {S : PP Mat} {I J K L I' J' K' : Ivl S}
variable {a b c d f g : Cut S}

/-- Surjective morphism between subquotients. -/
structure Epic (a : Cut S) (I J : Ivl S) : Prop where
  hom : a.Hom I J
  ran : a.ran = J.hi

lemma Iso.epic (ha : a.Iso I J) : a.Epic I J := ⟨ha.hom, ha.ran⟩

namespace Epic

variable (ha : a.Epic I J)
include ha

lemma rel : a.Rel I J := ha.hom.rel

lemma image_hi : a.image I.hi = J.hi := ha.rel.image_hi.trans ha.ran

lemma image_rev_image {X} (hx : J.Has X) : a.image (a.rev.image X) = X := by
  rw [ha.hom.image_rev_image hx, ha.ran, inf_of_le_left hx.2]

lemma rev_seq_self : a.rev ≫ₖ a = J.ident := Cut.rev_seq_self ha.ran ha.hom.mulVal

lemma rev_seq_self_assoc (hb : b.Rel J K) : a.rev ≫ₖ a ≫ₖ b = b := by
  rw [← seq_assoc, ha.rev_seq_self, hb.ident_seq]

lemma cancel (hb : b.Rel J K) (hc : c.Rel J K) (h : a ≫ₖ b = a ≫ₖ c) :
    b = c := by
  rw [← ha.rev_seq_self_assoc hb, h, ha.rev_seq_self_assoc hc]

lemma ran_seq (hb : b.Rel J K) : (a ≫ₖ b).ran = b.ran := by
  rw [Cut.ran_seq, ha.ran, hb.image_hi]

lemma seq (hb : b.Epic J K) : (a ≫ₖ b).Epic I K :=
  ⟨ha.hom.seq hb.hom, (ha.ran_seq hb.rel).trans hb.ran⟩

lemma ker_seq_image (hb : b.Rel J K) : a.image (a ≫ₖ b).ker = b.ker := by
  rw [ker_seq, ha.image_rev_image hb.has_ker]

/-- Factorization through the epimorphism by kernel containment. -/
lemma seq_factor (hb : b.Rel I K) (h : a.ker ≤ b.ker) :
    a ≫ₖ a.rev ≫ₖ b = b := by
  let A : Ivl S := ⟨a.ker, I.hi, ha.rel.has_ker.2⟩
  rw [← seq_assoc, Cut.seq_rev (I := A) ha.hom.dom rfl]
  exact Cut.ident_seq hb.dom_le h

lemma factor_hom (hb : b.Hom I K) (h : a.ker ≤ b.ker) :
    (a.rev ≫ₖ b).Hom J K where
  rel := ha.rel.rev.seq hb.rel
  dom := by rw [hb.dom_seq ha.rel.rev, dom_rev, ha.ran]
  mulVal := by rw [mulVal_seq, mulVal_rev, image_eq_mulVal h, hb.mulVal]

lemma rev_ran_seq (hb : b.Rel I K) : (a.rev ≫ₖ b).ran = b.ran := by
  rw [Cut.ran_seq, ran_rev, ha.hom.dom, hb.image_hi]

lemma factor_epic (hb : b.Epic I K) (h : a.ker ≤ b.ker) :
    (a.rev ≫ₖ b).Epic J K :=
  ⟨ha.factor_hom hb.hom h, (ha.rev_ran_seq hb.rel).trans hb.ran⟩

end Epic

/-- Commutative square: top, left, right, bottom. -/
abbrev Sq (t l r b : Cut S) : Prop := t ≫ₖ r = l ≫ₖ b

namespace Sq

variable {t l r : Cut S}

lemma w (h : Sq t l r b) : t ≫ₖ r = l ≫ₖ b := h

lemma flip (h : Sq t l r b) : Sq l t b r := h.symm

lemma rev (h : Sq t l r b) : Sq b.rev r.rev l.rev t.rev := by
  rw [Sq, ← rev_seq, ← rev_seq, h.w]

lemma image (h : Sq t l r b) (X) :
    r.image (t.image X) = b.image (l.image X) := by
  rw [← image_seq, ← image_seq, h.w]

lemma paste_horiz (h : Sq t l r b) (h' : Sq a r c d) :
    Sq (t ≫ₖ a) l c (b ≫ₖ d) := by
  rw [Sq, seq_assoc, h'.w, ← seq_assoc, h.w, seq_assoc]

lemma paste_vert (h : Sq t l r b) (h' : Sq b a c d) :
    Sq t (l ≫ₖ a) (r ≫ₖ c) d :=
  (h.flip.paste_horiz h'.flip).flip

lemma factor_left (h : Sq t l r b) (hl : l.Epic I K) (hb : b.Rel K L) :
    l.rev ≫ₖ t ≫ₖ r = b := by
  rw [h.w, hl.rev_seq_self_assoc hb]

lemma inv_vert (h : Sq t l r b) (ht : t.Rel I J)
    (hl : l.Iso I K) (hr : r.Iso J L) (hb : b.Rel K L) :
    Sq b l.rev r.rev t := by
  rw [Sq, ← h.factor_left hl.epic hb, seq_assoc, seq_assoc, hr.seq_rev, ht.seq_ident]

lemma inv_horiz (h : Sq t l r b) (ht : t.Iso I J)
    (hl : l.Rel I K) (hr : r.Rel J L) (hb : b.Iso K L) :
    Sq t.rev r l b.rev :=
  (h.flip.inv_vert hl ht hb hr).flip

lemma ker_le (h : Sq t l r b) : t.ker ≤ l.rev.image b.ker := by
  rw [← ker_seq, ← h.w]
  exact ker_le_seq _ _

lemma image_ker_le (h : Sq t l r b) (hl : l.Hom I K) (hb : b.Rel K L) :
    l.image t.ker ≤ b.ker :=
  (image_mono_right h.ker_le).trans
    ((hl.image_rev_image hb.has_ker).le.trans inf_le_left)

lemma image_ker (h : Sq t l r b) (ht : t.Rel I J)
    (hl : l.Iso I K) (hr : r.Iso J L) (hb : b.Rel K L) :
    l.image t.ker = b.ker := by
  refine le_antisymm (h.image_ker_le hl.hom hb) ?_
  have h' := (h.inv_vert ht hl hr hb).image_ker_le hl.rev_hom ht
  exact (hl.image_rev_image hb.has_ker).ge.trans (image_mono_right h')

end Sq

/-- Two quotients with equal kernel. The targets are canonically isomorphic. -/
structure Junction (I J K : Ivl S) (a b : Cut S) : Prop where
  left : a.Epic I J
  right : b.Epic I K
  ker : a.ker = b.ker

namespace Junction

variable (h : Junction I J K a b)
include h

lemma symm : Junction I K J b a :=
  ⟨h.right, h.left, h.ker.symm⟩

lemma iso : (a.rev ≫ₖ b).Iso J K where
  hom := h.left.factor_hom h.right.hom h.ker.le
  rev_hom := by
    rw [rev_seq, rev_rev]
    exact h.right.factor_hom h.left.hom h.ker.ge

lemma w : a ≫ₖ a.rev ≫ₖ b = b := h.left.seq_factor h.right.rel h.ker.le

lemma image (X) : (a.rev ≫ₖ b).image (a.image X) = b.image X := by
  rw [← image_seq, h.w]

lemma unique (hc : c.Rel J K) (hw : a ≫ₖ c = b) : c = a.rev ≫ₖ b :=
  h.left.cancel hc h.iso.rel (hw.trans h.w.symm)

lemma sq (h' : Junction I' J' K' c d) {k}
    (ha : Sq a f g c) (hb : Sq b f k d)
    (hg : g.Rel J J') (hk : k.Rel K K') :
    Sq (a.rev ≫ₖ b) g k (c.rev ≫ₖ d) := by
  apply h.left.cancel (h.iso.rel.seq hk) (hg.seq h'.iso.rel)
  rw [← seq_assoc, h.w, ← seq_assoc a g, ha.w, seq_assoc, h'.w, hb.w]

end Junction

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
