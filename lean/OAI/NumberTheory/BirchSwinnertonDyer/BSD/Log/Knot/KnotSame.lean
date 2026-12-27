module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log.Knot
variable {R : Type*} [Ring R]

/-- Literal equality of knots (all three objects and knot). -/
inductive Same : {X Y Z X' Y' Z' : Raw R} → Knot X Y Z → Knot X' Y' Z' → Prop where
| refl {X Y Z} (K : Knot X Y Z) : Same K K

variable {X Y Z X' Y' Z' X'' Y'' Z'' : Raw R}
  {K : Knot X Y Z} {K' : Knot X' Y' Z'} {K'' : Knot X'' Y'' Z''}

namespace Same

theorem symm (h : Same K K') : Same K' K := by cases h; exact .refl _

theorem trans (h : Same K K') (h' : Same K' K'') : Same K K'' := by cases h; exact h'

theorem fst (h : Same K K') : X = X' := by cases h; rfl

theorem snd (h : Same K K') : Y = Y' := by cases h; rfl

theorem tgt (h : Same K K') : Z = Z' := by cases h; rfl

theorem heq (h : Same K K') : HEq K K' := by cases h; rfl

theorem labeled (h : Same K K') : Nonempty K.Label ↔ Nonempty K'.Label := by cases h; rfl

end Same

theorem Tight.same (h : K.Tight) (h' : K'.Tight)
    (x : X = X') (y : Y = Y') (z : Z = Z')
    (e : K.map K' (eqToHom x) (eqToHom y) = eqToHom z) : Same K K' := by
  subst X' Y' Z'
  have f : K = K' := by
    change K.map K' (𝟙 _) (𝟙 _) = 𝟙 _ at e
    rw [map,h'.grid_hom] at e
    exact h.ext h' (by rw [← Category.comp_id K.hom, ← e,h.hom_inv_assoc,h'.grid_hom])
  subst K'
  exact .refl _

end BSD.Log.Knot

end OAI.NumberTheory.BirchSwinnertonDyer
