module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys.Shift

/-!
# The unit annulus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys

open CategoryTheory Limits

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : Sys C}

/-- Unit annulus: cokernel of the transition by 1. -/
def gr : Sys C ⥤ Sys C where
  obj X := cokernel (tr1 X)
  map f := cokernel.map _ _ _ _ (tr_naturality zero_le_one f).symm
  map_id X := cokernel.map_id _ _ _
  map_comp {X Y Z} f g := by
    rw [← cancel_epi (cokernel.π (tr1 X))]
    simp [cokernel.map]

def grπ (X : Sys C) : X ⟶ gr.obj X :=
  cokernel.π (tr1 X)

instance : Epi (grπ X) := inferInstanceAs (Epi (cokernel.π (tr1 X)))

@[reassoc]
lemma grπ_naturality (f : X ⟶ Y) : f ≫ grπ Y = grπ X ≫ gr.map f :=
  (cokernel.π_desc ..).symm

@[reassoc (attr := simp)]
lemma tr1_grπ (X : Sys C) : tr1 X ≫ grπ X = 0 :=
  cokernel.condition _

instance : (gr (C := C)).Additive where
  map_add {X Y} f g := by
    rw [← cancel_epi (grπ X), Preadditive.comp_add, ← grπ_naturality,
      ← grπ_naturality, ← grπ_naturality, Preadditive.add_comp]

lemma gr_map_tr1 (X : Sys C) : gr.map (tr1 X) = 0 := by
  rw [← cancel_epi (grπ _), comp_zero, ← grπ_naturality, tr1_grπ]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys
