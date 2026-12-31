module

public import OAI.NumberTheory.Langlands.AG.Homogeneous

/-!
# Homogeneous projections
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  [GradeLaw C] [HomogeneousSeeds C]
  {X Y Z : C} {f : Y ⟶ X}

namespace Op

lemma HasDegree.part_zero {α : Op f} {i j : ℤ} (ha : α.HasDegree i)
    (hf : BRep f) (h : j ≠ i) : α.part j = 0 := by
  apply ext
  intro T U _ _ _ _ s x
  have := hf s
  rw [part_act _ hf, DegMap.part_zero (ha s) (GradeLaw.split T) (GradeLaw.split U) h,
    zero_act]

lemma part_add (hf : BRep f) (α β : Op f) (i : ℤ) :
    (α + β).part i = α.part i + β.part i := by
  apply ext
  intro T U _ _ _ _ s x
  induction x using (GradeLaw.split T).inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,map_add]
  | homog j x hx =>
    simp only [add_act,part_action _ hf _ _ hx,LinearMap.add_apply,map_add]

lemma part_smul (hf : BRep f) (r : ℚ) (α : Op f) (i : ℤ) :
    (r • α).part i = r • α.part i := by
  apply ext
  intro T U _ _ _ _ s x
  induction x using (GradeLaw.split T).inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,map_add]
  | homog j x hx =>
    simp only [smul_act,part_action _ hf _ _ hx,LinearMap.smul_apply,map_smul]

def partₗ (hf : BRep f) (i : ℤ) : Op f →ₗ[ℚ] Op f where
  toFun α := α.part i
  map_add' α β := part_add hf α β i
  map_smul' r α := part_smul hf r α i

lemma zero_part (hf : BRep f) (i : ℤ) : (0 : Op f).part i = 0 :=
  map_zero (partₗ hf i)

end Op
end OAI.NumberTheory.Langlands.AG
