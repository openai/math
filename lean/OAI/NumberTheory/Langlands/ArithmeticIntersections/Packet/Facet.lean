module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutStep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Comparing two projections with matching kernel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {S : PP Mat} {D I J K : Ivl S} {x y : Cut S}

namespace Ivl

/-- The step maps out of D into I,J have equal kernel; the first is epic. -/
structure Facet (D I J : Ivl S) : Prop where
  src : D.Fwd I
  tgt : D.Fwd J
  onto : D.hi ⊔ I.lo = I.hi
  match_eq : D.hi ⊓ I.lo = D.hi ⊓ J.lo

/-- The induced map for a facet. -/
def mirror (D I J : Ivl S) := (D.step I).rev ≫ₖ D.step J

lemma rev_mirror (D I J : Ivl S) :
    (D.mirror I J).rev = D.mirror J I := by
  rw [mirror,Cut.rev_seq,Cut.rev_rev]; rfl

lemma mirror_image (p : D.Fwd I) (q : D.Fwd J) (hx : I.Has x) :
    (D.mirror I J).image x = (D.hi ⊓ x) ⊔ J.lo := by
  rw [mirror,Cut.image_seq,q.image_step (p.hom_step.rel.rev.has_image _),
    rev_step,p.image_step' hx,inf_comm]

namespace Facet

variable (h : D.Facet I J)
include h

lemma epic : (D.step I).Epic D I :=
  ⟨h.src.hom_step,h.src.ran_step.trans h.onto⟩

lemma ker_eq : (D.step I).ker = (D.step J).ker := by
  rw [h.src.ker_step,h.tgt.ker_step,inf_comm, h.match_eq, inf_comm]

lemma hom : (D.mirror I J).Hom I J :=
  h.epic.factor_hom h.tgt.hom_step h.ker_eq.le

lemma iso (onto : D.hi ⊔ J.lo = J.hi) :
    (D.mirror I J).Iso I J :=
  ⟨h.hom, by
    rw [rev_mirror]
    exact Facet.hom ⟨h.tgt,h.src,onto,h.match_eq.symm⟩⟩

lemma ran : (D.mirror I J).ran = D.hi ⊔ J.lo := by
  rw [← h.hom.rel.image_hi,mirror_image h.src h.tgt I.has_hi,
      inf_eq_left.mpr h.src.hi_le]

lemma image_le (hx : I.Has x) (hy : J.Has y) :
    (D.mirror I J).image x ≤ y ↔ D.hi ⊓ x ≤ y := by
  rw [mirror_image h.src h.tgt hx,sup_le_iff,and_iff_left hy.1]

lemma sym_preimage (hx : I.Has x) (hy : J.Has y)
    (e : D.hi ⊓ x = D.hi ⊓ y) :
    (D.mirror I J).rev.image y = x := by
  rw [rev_mirror,mirror_image h.tgt h.src hy,← e,
    sup_comm,← sup_inf_assoc_of_le _ hx.1,sup_comm _ D.hi,h.onto,inf_eq_right.mpr hx.2]

lemma sym_image (hx : I.Has x) (hy : J.Has y)
    (e : D.hi ⊓ x = D.hi ⊓ y) :
    (D.mirror I J).image x = y ⊓ (D.mirror I J).ran := by
  rw [← h.hom.image_rev_image hy,h.sym_preimage hx hy e]

lemma ker : (D.mirror I J).ker = I.lo := by
  have e := h.sym_preimage I.has_lo J.has_lo h.match_eq
  rwa [h.hom.rel.rev.image_lo,Cut.mulVal_rev] at e

end Facet

lemma fills {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    {S : RankPP Mat G} {D I : Ivl S} (h : D.Fwd I)
    (e : D.hi.gap (D.hi ⊓ I.lo) = I.rk) :
    D.hi ⊔ I.lo = I.hi := by
  rw [Cut.gap_of_ge inf_le_left,← Cut.gap_def,Cut.gap_eq] at e
  exact Ivl.eq_of_le_of_size_ge (sup_le h.hi_le I.le) e.symm.le

end Ivl

lemma Cut.Hom.lift_rev {a b : Cut S} (ha : a.Hom I K) (hb : b.Hom J K)
    (m : b.ker = J.lo) (r : a.ran ≤ b.ran) :
    (a ≫ₖ b.rev).Hom I J := by
  refine ⟨ha.rel.seq hb.rel.rev,?_,?_⟩
  · rw [Cut.dom_seq,dom_rev]
    apply le_antisymm (ha.rel.rev.has_image _).2
    rwa [← ha.image_le_iff I.has_hi hb.rel.has_ran, ha.rel.image_hi]
  · rw [Cut.mulVal_seq,ha.mulVal,hb.rel.rev.image_lo,mulVal_rev,m]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
