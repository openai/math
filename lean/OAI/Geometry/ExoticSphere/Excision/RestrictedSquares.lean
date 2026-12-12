import OAI.CategoryTheory.DG.BarColimitCriterion
import OAI.CategoryTheory.DG.BarGluing.ActionBaseChange

/-!
Full-image restrictions of a commuting square preserve the relevant Morita and Beck–Chevalley
conditions.
-/

namespace OAI

noncomputable section

open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
  OAI.CategoryTheory.DG.DGCat

namespace CategoryTheory.DG.TwoSidedBeckChevalley

variable {A X Y Z U V : DG.DGCat} {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

lemma cancel_horiz {s' : X ⟶ U} {u' : U ⟶ V} {v' : Z ⟶ V}
    (h : TwoSidedBeckChevalley s t u v) (w : CommSq s' u u' v')
    (p : TwoSidedBeckChevalley (s ≫ s') t u' (v ≫ v')) (d : SplitGenerates v) :
    TwoSidedBeckChevalley s' u u' v' :=
  ⟨h.fst.cancel_horiz w p.fst d, h.snd.cancel_vert w.flip p.snd d⟩

lemma cancel_vert {t' : Y ⟶ U} {u' : Z ⟶ V} {v' : U ⟶ V}
    (h : TwoSidedBeckChevalley s t u v) (w : CommSq v t' u' v')
    (p : TwoSidedBeckChevalley s (t ≫ t') (u ≫ u') v') (d : SplitGenerates u) :
    TwoSidedBeckChevalley v t' u' v' :=
  (h.swap.cancel_horiz w.flip p.swap d).swap

lemma post_iff (w : CommSq s t u v) {f : Z ⟶ V} (hf : QuasiFullyFaithful f) :
    TwoSidedBeckChevalley s t (u ≫ f) (v ≫ f) ↔ TwoSidedBeckChevalley s t u v :=
  ⟨fun h => ⟨BeckChevalley.back_post w f (fun _ _ => hf _ _) h.fst,
    BeckChevalley.back_post w.flip f (fun _ _ => hf _ _) h.snd⟩,
   fun h => ⟨(h.fst.post_iff_pairs f).mpr (fun _ _ => hf _ _),
    (h.snd.post_iff_pairs f).mpr (fun _ _ => hf _ _)⟩⟩

lemma morita_horiz (w : CommSq s t u v) (hs : MoritaEquivalence s) (hv : MoritaEquivalence v) :
    TwoSidedBeckChevalley s t u v :=
  ⟨BeckChevalley.morita_horiz w hs hv, BeckChevalley.morita_vert w.flip hs hv⟩

variable {A' X' Y' Z' : DG.DGCat}
    {s' : A' ⟶ X'} {t' : A' ⟶ Y'} {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'}

lemma morita_iff (w : CommSq s t u v) (w' : CommSq s' t' u' v')
    {a : A ⟶ A'} {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (ha : MoritaEquivalence a) (hx : MoritaEquivalence x) (hy : MoritaEquivalence y)
      (hz : MoritaEquivalence z)
    (hs : s ≫ x = a ≫ s') (ht : t ≫ y = a ≫ t')
    (hu : u ≫ z = x ≫ u') (hv : v ≫ z = y ≫ v') :
    TwoSidedBeckChevalley s t u v ↔ TwoSidedBeckChevalley s' t' u' v' :=
  let p := BeckChevalley.morita_iff w w' ha hx hy hz hs ht hu hv
  let q := BeckChevalley.morita_iff w.flip w'.flip ha hy hx hz ht hs hv hu
  ⟨fun h => ⟨p.mp h.fst, q.mp h.snd⟩, fun h => ⟨p.mpr h.fst, q.mpr h.snd⟩⟩

end CategoryTheory.DG.TwoSidedBeckChevalley

namespace Geometry.ExoticSphere.Excision.ChamberOverlap
open OAI.CategoryTheory.DG.BarGluing

variable {A X Y Z : DGCat}

abbrev FullImage (s : A ⟶ X) : DGCat := FullDGSubcat X (Set.range s.obj)

abbrev incl (s : A ⟶ X) : FullImage s ⟶ X := FullDGSubcat.incl _

def factorThroughImage (s : A ⟶ X) : A ⟶ FullImage s := FullDGSubcat.lift _ s (fun a => ⟨a, rfl⟩)

lemma factorThroughImage_incl (s : A ⟶ X) : factorThroughImage s ≫ incl s = s := rfl

lemma fills_factorThroughImage (s : A ⟶ X) : SplitGenerates (factorThroughImage s) := by
  intro M h
  rintro ⟨x, a, rfl⟩
  exact h a

lemma ff_incl (s : A ⟶ X) : QuasiFullyFaithful (incl s) := FullDGSubcat.ff _

variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

def imageMap (e : s ≫ u = t ≫ v) : FullImage s ⟶ FullImage v :=
  FullDGSubcat.map _ _ u <| by
    rintro _ ⟨a, rfl⟩
    exact ⟨t.obj a, obj_congr e.symm a⟩

lemma imageMap_incl (e : s ≫ u = t ≫ v) :
    imageMap e ≫ incl v = incl s ≫ u := rfl

lemma factorThroughImage_imageMap (e : s ≫ u = t ≫ v) :
    factorThroughImage s ≫ imageMap e = t ≫ factorThroughImage v := by
  rw [← cancel_mono (incl v), assoc, assoc, imageMap_incl, factorThroughImage_incl,
    ← assoc, factorThroughImage_incl, e]

lemma morita_imageMap (e : s ≫ u = t ≫ v) (ht : SplitGenerates t) (hu : QuasiFullyFaithful u) :
    MoritaEquivalence (imageMap e) := by
  refine ⟨QuasiFullyFaithful.left ?_ (ff_incl v), SplitGenerates.of_comp
      (f := factorThroughImage s) ?_⟩
  · rw [imageMap_incl]
    exact (ff_incl s).comp hu
  · rw [factorThroughImage_imageMap]
    exact ht.comp (fills_factorThroughImage v)

lemma fullImage_sq (w : CommSq s t u v) : CommSq (factorThroughImage s) t (incl s ≫ u) v :=
  ⟨by rw [← assoc, factorThroughImage_incl, w.w]⟩

def RestrictedBC (s : A ⟶ X) (t : A ⟶ Y) (u : X ⟶ Z) (v : Y ⟶ Z) : Prop :=
  TwoSidedBeckChevalley (factorThroughImage s) t (incl s ≫ u) v

namespace RestrictedBC

lemma sq (h : RestrictedBC s t u v) : CommSq s t u v :=
  ⟨by rw [← factorThroughImage_incl s, assoc]; exact (TwoSidedBeckChevalley.sq h).w⟩

lemma both (h : RestrictedBC s t u v) :
    TwoSidedBeckChevalley (factorThroughImage s) t (imageMap h.sq.w) (factorThroughImage v) := by
  apply (TwoSidedBeckChevalley.post_iff ⟨factorThroughImage_imageMap _⟩ (ff_incl v)).mp
  rw [imageMap_incl, factorThroughImage_incl]
  exact h

lemma full (h : RestrictedBC s t u v) (hs : SplitGenerates s) : TwoSidedBeckChevalley s t u v := by
  have m : MoritaEquivalence (incl s) :=
    ⟨ff_incl s, SplitGenerates.of_comp (f := factorThroughImage s) (by rwa [factorThroughImage_incl])⟩
  exact (TwoSidedBeckChevalley.morita_iff (fullImage_sq h.sq) h.sq
    (a := 𝟙 _) (y := 𝟙 _) (z := 𝟙 _)
    (WeakEq.id A) m (WeakEq.id Y) (WeakEq.id Z)
    (by rw [factorThroughImage_incl, id_comp]) (by rw [comp_id, id_comp])
    (by rw [comp_id]) (by rw [comp_id, id_comp])).mp h

lemma morita_iff {A' X' Y' Z' : DGCat}
    {s' : A' ⟶ X'} {t' : A' ⟶ Y'} {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'}
    (w : CommSq s t u v) (w' : CommSq s' t' u' v')
    {a : A ⟶ A'} {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (ha : MoritaEquivalence a) (hx : MoritaEquivalence x) (hy : MoritaEquivalence y)
      (hz : MoritaEquivalence z)
    (hs : s ≫ x = a ≫ s') (ht : t ≫ y = a ≫ t')
    (hu : u ≫ z = x ≫ u') (hv : v ≫ z = y ≫ v') :
    RestrictedBC s t u v ↔ RestrictedBC s' t' u' v' :=
  TwoSidedBeckChevalley.morita_iff (fullImage_sq w) (fullImage_sq w') ha
    (morita_imageMap hs ha.2 hx.1) hy hz
    (factorThroughImage_imageMap hs) ht
    (by rw [assoc, hu, ← assoc, ← imageMap_incl hs, assoc]) hv

/-- Given span `TwoSidedBeckChevalley` on each seam and `TwoSidedBeckChevalley` on the change of
left action, get restricted `TwoSidedBeckChevalley` on through-change. -/
lemma carry {P Q : DGCat} {l r : P ⟶ A} {l' r' : Q ⟶ Y} {k : P ⟶ Q}
    (w : CommSq s t u v)
    (span : TwoSidedBeckChevalley l r s s)
    (span' : TwoSidedBeckChevalley l' r' v v)
    (change : TwoSidedBeckChevalley l k t l')
    (right : r ≫ t = k ≫ r') :
    RestrictedBC s t u v := by
  have up : TwoSidedBeckChevalley l r (factorThroughImage s) (factorThroughImage s) := by
    have e : CommSq l r (factorThroughImage s) (factorThroughImage s) := ⟨by
      rw [← cancel_mono (incl s), assoc, assoc, factorThroughImage_incl, span.sq.w]⟩
    apply (TwoSidedBeckChevalley.post_iff e (ff_incl s)).mp
    rwa [factorThroughImage_incl]
  refine up.cancel_vert (fullImage_sq w) ?_ (fills_factorThroughImage s)
  rw [right, (fullImage_sq w).w]
  exact change.vert span'

lemma biBC_of_restrictedBC {A' X' Y' Z' : DGCat}
    {s' : A' ⟶ X'} {t' : A' ⟶ Y'} {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'}
    {a : A' ⟶ A} {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z}
    (w : CommSq s t u v)
    (parts : TwoSidedBeckChevalley s' t' u' v')
    (left : RestrictedBC a t' t y) (right : RestrictedBC x u' u z)
    (top : a ≫ s = s' ≫ x)
    (bottom : y ≫ v = v' ≫ z)
    (ha : SplitGenerates a) (hx : SplitGenerates x) (hy : SplitGenerates y) :
    TwoSidedBeckChevalley s t u v := by
  refine (left.full ha).cancel_horiz w ?_ hy
  rw [top, bottom]
  exact parts.horiz (right.full hx)

lemma middle {U V : DGCat} {a : X ⟶ U} {b : U ⟶ V} {c : Z ⟶ V}
    (h : RestrictedBC s t u v)
    (w : CommSq a u b c)
    (outer : TwoSidedBeckChevalley (s ≫ a) t b (v ≫ c)) :
    TwoSidedBeckChevalley (incl s ≫ a) (imageMap h.sq.w) b (incl v ≫ c) := by
  refine h.both.cancel_horiz ⟨?_⟩ ?_ (fills_factorThroughImage v)
  · rw [assoc, w.w, ← assoc (imageMap _), imageMap_incl, assoc]
  · rwa [← assoc, factorThroughImage_incl, ← assoc, factorThroughImage_incl]

end RestrictedBC
end Geometry.ExoticSphere.Excision.ChamberOverlap

end

end OAI
