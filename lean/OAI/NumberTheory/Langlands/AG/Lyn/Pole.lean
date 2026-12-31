module

public import OAI.NumberTheory.Langlands.AG.CubeBar

/-! # The poles 0 and ∞ of the projective line -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Lyn
open Space

variable {k : Type} [CommRing k] {X Y : Space k}

/-- The section 0 or ∞, zero in one of the two standard charts. -/
def pole (X : Space k) (i : Fin 2) : X ⟶ Lyn X := Bar.lift (𝟙 X) 0 ≫ chart X i

lemma pole_one : pole X 1 = top X := rfl

@[reassoc (attr := simp)]
lemma pole_π (i : Fin 2) : pole X i ≫ π X = 𝟙 X := rfl

lemma pole_map (i : Fin 2) (f : X ⟶ Y) : pole X i ≫ map f = f ≫ pole Y i := rfl

lemma pole_square (f : X ⟶ Y) (i : Fin 2) :
    IsPullback f (pole X i) (pole Y i) (map f) := by
  refine .of_bot ?_ rfl (pullback f)
  rw [pole_π, pole_π]
  exact .of_vert_isIso ⟨rfl⟩

end OAI.NumberTheory.Langlands.AG.Lyn
