module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Kit
public import OAI.NumberTheory.Langlands.Tensor.OnStamp

/-!
# Changing kits, preserving the integral setting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

set_option backward.isDefEq.respectTransparency.types false in
/-- Morphism to another kit on exactly the same object system.
In the applications specializes bounded generic arrows to bounded local arrows.
The coarse caps (`Pays`) need have no functoriality! -/
structure Shift {C : Ac.{0}} [Tensor C] {D : Tensor.OnStamp (Tensor.stamp C)}
    (k : Kit C) (k' : Kit D.cat) where
  map {X Y : C} : Mor X Y → Mor (C := D.cat) X Y
  map_id (X : C) : map (aid X) = aid _
  map_add {X Y} (f g : Mor X Y) : map (f+g) = map f + map g
  map_seq {X Y Z} (f : Mor X Y) (g : Mor Y Z) : map (f ≫ₐ g) = map f ≫ₐ map g
  map_tensor {X Y Z W} (f : Mor X Y) (g : Mor Z W) : map (f ⊗ₐ g) = map f ⊗ₐ map g
  map_assoc (X Y Z) : map (tAssoc X Y Z).hom = (tAssoc _ _ _).hom
  map_braid (X Y) : map (tBraid X Y).hom = (tBraid _ _).hom
  map_lunit (X) : map (tLUnit X).hom = (tLUnit _).hom
  map_runit (X) : map (tRUnit X).hom = (tRUnit _).hom
  map_inl (X Y) : map (bip.inl : Mor X (bip X Y)) = bip.inl
  map_inr (X Y) : map (bip.inr : Mor Y (bip X Y)) = bip.inr

  rank (X) : k'.rank X = k.rank X
  fits (X) : k'.fits X = k.fits X

  free {X Y} {f : Mor X Y} : k.Free f → k'.Free (map f)
  lift {X Y} {g : Mor (C := D.cat) X Y} : k'.Free g → ∃ f, k.Free f ∧ map f = g

variable {C : Ac.{0}} [Tensor C]

def Shift.refl (k : Kit C) : Shift (D := Tensor.onStamp C) k k where
  map f := f
  map_id _ := rfl
  map_add _ _ := rfl
  map_seq _ _ := rfl
  map_tensor _ _ := rfl
  map_assoc _ _ _ := rfl
  map_braid _ _ := rfl
  map_lunit _ := rfl
  map_runit _ := rfl
  map_inl _ _ := rfl
  map_inr _ _ := rfl
  rank _ := rfl
  fits _ := rfl
  free h := h
  lift h := ⟨_,h,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
