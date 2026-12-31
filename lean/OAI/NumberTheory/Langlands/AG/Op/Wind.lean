module

public import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.AG.Strong
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Strong cover

A convenient dimension certificate along an itinerary, especially
for incidences with more than one component.
-/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op

open Langlands
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {X Y Z : Space k} {d e : ℤ} {f : X ⟶ Y}

/-- Pointwise-covered by spaces strong of relative dimension d. -/
def Wind (f : X ⟶ Y) (d : ℤ) : Prop :=
  ∀ x : X.Pt, ∃ (W : Space k) (h : W ⟶ X) (α : Op (h ≫ f)),
    Strong α (-d) ∧ x ∈ Set.range (ptMap h)

lemma Strong.wind {α : Op f} (h : Strong α (-d)) : Wind f d :=
  fun x => ⟨X, 𝟙 X, α, h, x, by simp⟩

lemma Wind.base (h : Wind f d) {X' Y' : Space k}
    {u : X' ⟶ X} {f' : X' ⟶ Y'} {v : Y' ⟶ Y}
    (s : IsPullback u f' f v) : Wind f' d := by
  intro x
  obtain ⟨W,p,α,w,y,hy⟩ := h (ptMap u x)
  let t := pb.isPullback p u
  obtain ⟨z,_,rfl⟩ := t.exists_pt y x hy
  exact ⟨_, _, _, w.base (t.paste_vert s), z, rfl⟩

lemma Wind.comp (h : Wind f d) {g : Y ⟶ Z} (h' : Wind g e) :
    Wind (f ≫ g) (d+e) := by
  intro x
  obtain ⟨W,p,α,w,y,hy⟩ := h' (ptMap f x)
  let s := pb.isPullback f p
  obtain ⟨z,rfl,_⟩ := s.exists_pt x y hy.symm
  obtain ⟨V,q,β,v,t,rfl⟩ := h.base s z
  rw [add_comm d, neg_add]
  refine ⟨V,q ≫ pb.fst .., _, w.thenAs v ?_, t, ?_⟩
  · rw [Category.assoc, ← s.w_assoc, Category.assoc]
  · rw [ptMap_comp]

lemma Wind.of_surjective {g : Z ⟶ X} (h : Wind (g ≫ f) d)
    (s : Function.Surjective (ptMap g)) : Wind f d := by
  rintro x
  obtain ⟨y,rfl⟩ := s x
  obtain ⟨W,p,α,w,z,rfl⟩ := h y
  exact ⟨W,p ≫ g, α,w,z, by rw [ptMap_comp]⟩

end OAI.NumberTheory.Langlands.AG.Op
