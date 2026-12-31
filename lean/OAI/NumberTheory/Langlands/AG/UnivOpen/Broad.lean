module

public import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Diagonal

/-! # Universal openness -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space
variable {k : Type} [CommRing k] {X Y Z W : Space k}

structure UnivOpen (f : X ⟶ Y) : Prop where
  open_base {Z W : Space k} {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y} :
    IsPullback a b f g → IsOpenMap (ptMap b)

namespace UnivOpen

open Langlands

variable {f : X ⟶ Y}

lemma isOpenMap (hf : UnivOpen f) : IsOpenMap (ptMap f) :=
  hf.open_base .of_id_fst

lemma base (hf : UnivOpen f) {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y}
    (sq : IsPullback a b f g) : UnivOpen b where
  open_base _sq := hf.open_base (_sq.paste_horiz sq)

lemma comp {g : Y ⟶ Z} (hf : UnivOpen f) (hg : UnivOpen g) : UnivOpen (f ≫ g) where
  open_base {T U a b c} sq := by
    let s := pb.isPullback g c
    obtain ⟨w,e,e'⟩ := s.exists_lift (a ≫ f) b (by rw [Category.assoc,sq.w])
    subst b
    have sw : IsPullback a w f (pb.fst g c) := .of_bot sq e.symm s
    rw [ptMap_comp']
    exact (hg.open_base s).comp (hf.open_base sw)

lemma etale (h : Etale f) : UnivOpen f where
  open_base sq := by
    have t := (h.base sq).smooth
    exact t.flat.isOpenMap t.locallyFinitePresentation


lemma openImm (h : OpenImm f) : UnivOpen f := etale h.etale

lemma of_isIso (f : X ⟶ Y) [IsIso f] : UnivOpen f :=
  openImm (.of_isIso _)

lemma cancel {g : Y ⟶ Z} (h : UnivOpen (f ≫ g)) (hd : UnivOpen (diagonal g)) :
    UnivOpen f :=
  (hd.base (diagonal_graph f (g := g) rfl).choose_spec).comp (h.base (pb.isPullback _ _))

lemma cancel_etale {g : Y ⟶ Z} (h : UnivOpen (f ≫ g)) (hg : Etale g) : UnivOpen f :=
  h.cancel (openImm hg.etale_diag)

lemma of_comp {p : Z ⟶ X} (h : UnivOpen (p ≫ f))
    (hp : Function.Surjective (ptMap p)) : UnivOpen f where
  open_base {_ _ a b c} sq := by
    have s := pb.isPullback p a
    have r := h.open_base (s.paste_vert sq)
    rw [ptMap_comp'] at r
    have surj : Function.Surjective (ptMap (pb.snd p a)) := by
      rw [← Set.range_eq_univ,s.flip.range_ptMap,Set.range_eq_univ.mpr hp]
      rfl
    intro t ht
    rw [← Set.image_preimage_eq t surj, ← Set.image_comp]
    exact r _ (ht.preimage (continuous_ptMap _))

lemma cancel_chart {g : Y ⟶ Z} (h : UnivOpen (f ≫ g))
    {p : W ⟶ Y} (hp : Etale p) (hs : Function.Surjective (ptMap p))
    (hg : Etale (p ≫ g)) : UnivOpen f := by
  have hp' := etale hp
  have sq := pb.isPullback f p
  have h' := (hp'.base sq.flip).comp h
  rw [← Category.assoc, sq.w, Category.assoc] at h'
  apply of_comp (p := pb.fst f p)
  · rw [sq.w]
    exact (h'.cancel_etale hg).comp hp'
  · rw [← Set.range_eq_univ,sq.range_ptMap,Set.range_eq_univ.mpr hs]
    rfl

end UnivOpen
end OAI.NumberTheory.Langlands.AG
