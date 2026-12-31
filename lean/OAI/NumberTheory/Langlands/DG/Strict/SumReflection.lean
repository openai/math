module

public import OAI.NumberTheory.Langlands.DG.Arity.Preserve

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Strict

open CategoryTheory Limits Arity

variable {C : DGCat} {D : DGCat} {F : Strict C D} {I : Type}

/-- Coproduct of universal arrows. -/
theorem sums_reflect {x : I → D.Obj} {y : I → C.Obj}
    {u : ∀ i, x i ⟶ F.h.obj (y i)} (r : ∀ i, F.Reflects (u i))
    {X} {j : ∀ i, x i ⟶ X} (a : Sums j)
    {Y} {k : ∀ i, y i ⟶ Y} (b : Sums k)
    (v : X ⟶ F.h.obj Y) (e : ∀ i, j i ≫ v = u i ≫ F.h.map (k i)) :
    F.Reflects v := by
  intro Z
  have w i (f : Y ⟶ Z) : j i ≫ v ≫ F.h.map f = u i ≫ F.h.map (k i ≫ f) := by
    rw [← Category.assoc,e,Category.assoc,F.h.map_comp]
  constructor
  · intro f g h
    beta_reduce at h
    exact b.ext (fun i => (r i).ext (by rw [← w,← w,h]))
  intro z
  choose g hg using fun i => (r i).desc (j i ≫ z)
  obtain ⟨f,hf⟩ := b.desc g
  exact ⟨f,a.ext (fun i => (w i f).trans (by rw [hf,hg]))⟩

theorem hasReflection_sum [HasCoproducts.{0} C.Obj] {x : I → D.Obj}
    {X} {j : ∀ i, x i ⟶ X} (a : Sums j) (r : ∀ i, F.HasReflection (x i)) :
    F.HasReflection X := by
  choose y u h using r
  obtain ⟨v,e⟩ := a.desc (fun i => u i ≫ F.h.map (Sigma.ι y i))
  exact ⟨_,_,sums_reflect h a (sigma_sums y) v e⟩

end Strict
end OAI.NumberTheory.Langlands.DG
