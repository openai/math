module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Aisle

/-!
# Additivity for glance functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications DG

open Rees

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
 (D : DGCat.{0})

lemma add_atGens : (atGens (S := S) D).Additive where
  map_add := by
    intro X Y f g
    ext s
    exact atV_add f g _

lemma atGens_zero (z : Enh (cpx S) D) {a b : S} (u : a ⟶ b) (hu : u = 0) :
    ((atGens _).obj z).map u = 0 := by
  subst u
  exact (cpx.ι S ⋙ z.h).map_zero a b

variable (r : Aisle S)

lemma add_glance : (r.glance D).Additive where
  map_add := by
    intro X Y f g
    ext a
    simp [r.glance_app]

lemma glance_zero (z : r.Pack D) {a b : Pad r.d} (u : a ⟶ b) (hu : u.s = 0) :
    ((r.glance D).obj z).map u = 0 :=
  (show r.Possible ((r.glance D).obj z) from ⟨z,⟨.refl _⟩⟩).bi.zero_of_s u hu

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
