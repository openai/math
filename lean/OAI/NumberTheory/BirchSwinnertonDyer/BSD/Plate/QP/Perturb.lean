module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary

/-!
# Affine-linear perturbation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]
  {X Y : QP R} {I : Type} [Fintype I]

/-- Perturb a function by an affine-linear function. -/
@[instance_reducible]
def perturb (e : X ⟶ affine R I) (g : X ⟶ ga R) (a : Option I → R) : X ⟶ ga R where
  hom :=
    { app := fun {S} _ s x =>
        s (a none) + (∑ i : I, s (a (some i)) * (e.hom.app s x i)) + (g.hom.app s x : S)
      naturality := by
        intros S T _ _ s t j h x
        subst t
        rw [e.hom.naturality, g.hom.naturality]
        change _ = j (_ + _ + _)
        rw [map_add, map_add, map_sum]
        simp only [map_mul]
        rfl }

variable (e : X ⟶ affine R I) (g : X ⟶ ga R) (a : Option I → R)

lemma perturb_app (s : R →+* S) (x : X.space.pt s) :
    (perturb e g a).hom.app s x =
      s (a none) + (∑ i : I, s (a (some i)) * (e.hom.app s x i)) + (g.hom.app s x : S) :=
  rfl

lemma perturb_bc (f : R →+* S) :
    (perturb e g a).bc f = perturb (e.bc f) (g.bc f) (f ∘ a) :=
  rfl

lemma perturb_pull (j : Y ⟶ X) :
    j ≫ perturb e g a = perturb (j ≫ e) (j ≫ g) a :=
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
