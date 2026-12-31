module

public import OAI.NumberTheory.Langlands.DG.IsComma.CommaAPI
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DG.Linear

/-!
# Universal arrows in comma categories

Comma objects where the arrow is universal towards the right are the
left orthogonal of the kernel of the left projection. Thus they are
stable, and projection there is fully faithful.
-/

public section

namespace OAI.NumberTheory.Langlands.DG.IsComma

open CategoryTheory Limits
open scoped ZeroObject

variable {C : DGCat} {D : DGCat} {E : DGCat} {T : DGCat} {F : Strict C E} {G : Strict D E}
    {p : Strict T C} {q : Strict T D}
    {arr : ∀ X, F.obj (p.obj X) ⟶ G.obj (q.obj X)}
    (h : IsComma F G p q arr) {X : T.Obj}

-- Expanded form of Strict.Reflects to keep imports minimal.
@[expose] def good (_ : IsComma F G p q arr) (X : T.Obj) : Prop :=
  ∀ Z, Function.Bijective fun f : q.obj X ⟶ Z => arr X ≫ G.h.map f

include h

lemma surjective (hx : h.good X) (Y) : Function.Surjective (@p.h.map X Y) := by
  intro a
  obtain ⟨b,s⟩ := (hx _).surjective (F.h.map a ≫ arr Y)
  obtain ⟨f,rfl,_⟩ := h.full a b s
  exact ⟨f,rfl⟩

lemma end_iso (hx : h.good X) (f : X ⟶ X) (e : p.h.map f = 𝟙 _) : IsIso f := by
  have r : q.h.map f = 𝟙 _ := by
    apply (hx _).injective
    beta_reduce
    erw [h.natural, e, F.h.map_id, G.h.map_id, Category.comp_id, Category.id_comp]
  exact h.iso f (e.symm ▸ inferInstance) (r.symm ▸ inferInstance)


variable [Stable C] [Stable T]

lemma bijective (hx : h.good X) (Y) : Function.Bijective (@p.h.map X Y) := by
  refine ⟨fun f g e => sub_eq_zero.mp ?_, h.surjective hx Y⟩
  obtain ⟨_,u,v⟩ := T.triCat.fiber (f-g)
  obtain ⟨a,r⟩ := (p.exact v).lift (k := 𝟙 _) (by
    rw [Functor.map_sub, e, sub_self, comp_zero])
  obtain ⟨b,rfl⟩ := h.surjective hx _ a
  have := h.end_iso hx (b ≫ u) (by rw [Functor.map_comp]; exact r)
  rw [← cancel_epi (b ≫ u), Category.assoc, v.comp, comp_zero, comp_zero]

lemma orthogonal (hx : h.good X) :
    T.triCat.lorth (fun Y => IsZero (p.obj Y)) X :=
  fun Y z _ => (h.bijective hx Y).injective (z.eq_of_tgt ..)

lemma orthogonal_surjective (hx : T.triCat.lorth (fun Y => IsZero (p.obj Y)) X) (Y) :
    Function.Surjective (@p.h.map X Y) := by
  obtain ⟨W,i,j,e⟩ := h.essSurj (x := p.obj Y) (y := q.obj Y) 0
  have z : arr W = 0 := by rw [← cancel_mono (G.h.map j.hom),e,zero_comp,comp_zero]
  have hs {A} (a : p.obj A ⟶ p.obj W) : ∃ f : A ⟶ W, p.h.map f = a := by
    obtain ⟨f,r,_⟩ := h.full a 0 (by rw [z, Functor.map_zero, comp_zero, comp_zero])
    exact ⟨f,r⟩
  obtain ⟨g,e⟩ := hs i.inv
  obtain ⟨_,c,t⟩ := T.triCat.cone g
  intro a
  obtain ⟨f,s⟩ := hs (a ≫ i.inv)
  obtain ⟨b,r⟩ := t.lift (k := f) (hx _ ((p.exact t).iso₁_iff.mp (by rw [e]; infer_instance)) _)
  exact ⟨b, by rw [← cancel_mono i.inv, ← s, ← r, Functor.map_comp, e]⟩


lemma orthogonal_iff :
    T.triCat.lorth (fun Y => IsZero (p.obj Y)) X ↔ h.good X := by
  refine ⟨fun hx Z => ⟨fun f g e => ?_, fun f => ?_⟩, h.orthogonal⟩
  · obtain ⟨W,i,j,_⟩ := h.essSurj (x := 0) (y := Z) 0
    obtain ⟨a,_,r⟩ := h.full (X := X) (Y := W) 0 ((f-g) ≫ j.inv) (by
      rw [Functor.map_comp, ← Category.assoc, Functor.map_sub, Preadditive.comp_sub,
        sub_eq_zero.mpr e, zero_comp, Functor.map_zero, zero_comp])
    rw [← sub_eq_zero, ← cancel_mono j.inv, ← r, hx W ((isZero_zero _).of_iso i) a,
      Functor.map_zero, zero_comp]
  · obtain ⟨W,i,j,e⟩ := h.essSurj f
    obtain ⟨g,s⟩ := h.orthogonal_surjective hx W i.inv
    refine ⟨q.h.map g ≫ j.hom, ?_⟩
    beta_reduce
    erw [Functor.map_comp, ← Category.assoc, h.natural, s, Category.assoc, e,
      ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, F.h.map_id, Category.id_comp]

theorem stable_good : T.triCat.Stable h.good :=
  ((C.triCat.stable_zero.comap p.exact).lorth).congr fun _ => h.orthogonal_iff

end OAI.NumberTheory.Langlands.DG.IsComma
