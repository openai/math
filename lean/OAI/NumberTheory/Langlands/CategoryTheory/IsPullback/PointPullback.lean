module

public import OAI.NumberTheory.Langlands.AG.PointEq
public import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Points of pullbacks
-/

public section

open OAI.NumberTheory.Langlands.AG Space

namespace OAI.NumberTheory.Langlands.CategoryTheory.IsPullback
open _root_.CategoryTheory
open scoped _root_.CategoryTheory.IsPullback
open Langlands

variable {k : Type} [CommRing k] {P X Y Z : Space k}
  {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  (h : IsPullback a b f g)

include h

lemma pt_comm (p : P.Pt) : ptMap f (ptMap a p) = ptMap g (ptMap b p) := by
  rw [← ptMap_comp, h.w, ptMap_comp]

lemma exists_pt (x : X.Pt) (y : Y.Pt) (e : ptMap f x = ptMap g y) :
    ∃ p, ptMap a p = x ∧ ptMap b p = y := by
  induction x with | point A x px =>
  induction y with | point B y py =>
  rw [ptMap_point, ptMap_point, point_eq_iff] at e
  obtain ⟨D,φ,ψ,r,rfl,rfl,e⟩ := e
  rw [← f.naturality, ← g.naturality] at e
  obtain ⟨t,hx,hy⟩ := h.exists_app _ _ e
  exact ⟨point t r, by rw [ptMap_point,hx,point_map], by rw [ptMap_point,hy,point_map]⟩

lemma pt_image_preimage (S : Set Y.Pt) :
    ptMap a '' (ptMap b ⁻¹' S) = ptMap f ⁻¹' (ptMap g '' S) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,hp,(h.pt_comm p).symm⟩

  · rintro ⟨y,hy,e⟩
    obtain ⟨p,rfl,rfl⟩ := h.exists_pt x y e.symm
    exact ⟨_,hy,rfl⟩

lemma range_ptMap :
    Set.range (ptMap a) = ptMap f ⁻¹' Set.range (ptMap g) := by
  simpa only [Set.preimage_univ, Set.image_univ] using h.pt_image_preimage Set.univ

end OAI.NumberTheory.Langlands.CategoryTheory.IsPullback
