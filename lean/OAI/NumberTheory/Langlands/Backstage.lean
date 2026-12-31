module

public import OAI.NumberTheory.Langlands.BiAF.BiExact
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Backstage categories

A weak notion of module category, with realization in the tensor category.
Used in P4: an active-slot category with passive tensor batteries.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

structure Backstage (C M : Ac) [Tensor C] where
  /-- Exact realization. -/
  see : AF M C
  /-- Action by passive tensor. -/
  act : BiAF C M M
  over (X : C) (B : M) : IsoA (see (act X B)) (X ⊗ₒ see B)

namespace Backstage

variable {C M : Ac} [Tensor C] (W : Backstage C M)

structure Lift (X : C) where
  obj : M
  iso : IsoA (W.see obj) X

@[instance_reducible] def plain (B : M) : W.Lift (W.see B) := ⟨B, .refl _⟩

variable {W}

namespace Lift

variable {X Y : C}

/-- An iso lifts. -/
def Has (A : W.Lift X) (B : W.Lift Y) (e : IsoA X Y) : Prop :=
  ∃ g : IsoA A.obj B.obj, W.see.map g.hom ≫ₐ B.iso.hom = A.iso.hom ≫ₐ e.hom

@[instance_reducible] def move (A : W.Lift X) (e : IsoA X Y) : W.Lift Y :=
  ⟨A.obj, A.iso.trans e⟩

/-- Tensor a passive object on the left. -/
@[instance_reducible] def pad (A : W.Lift X) (Y : C) : W.Lift (Y ⊗ₒ X) :=
  ⟨W.act Y A.obj, (W.over Y _).trans ((IsoA.refl Y).tensor A.iso)⟩

end Lift

variable (W) [Abel C] [Abel M]

/-- The data form a realization of a weak action.
Associator and unitor are only required to admit isomorphic lifts,
not necessarily coherent or natural. -/
structure Good : Prop where
  see_exact : W.see.Exact
  act_exact : W.act.Exact
  natural {X Y : C} {A B : M} (f : Mor X Y) (g : Mor A B) :
    W.see.map (W.act.map f g) ≫ₐ (W.over Y B).hom =
      (W.over X A).hom ≫ₐ f ⊗ₐ W.see.map g
  assoc (X Y : C) (B : M) :
    ∃ e : IsoA (W.act (X ⊗ₒ Y) B) (W.act X (W.act Y B)),
      W.see.map e.hom ≫ₐ (W.over X (W.act Y B)).hom ≫ₐ X ◁ₐ (W.over Y B).hom =
        (W.over (X ⊗ₒ Y) B).hom ≫ₐ (tAssoc X Y (W.see B)).hom
  unit (B : M) : ∃ e : IsoA (W.act (tUnit C) B) B,
    W.see.map e.hom = (W.over _ B).hom ≫ₐ (tLUnit _).hom

end Backstage
end OAI.NumberTheory.Langlands
