module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Defs

/-!
# Strict interface to Serre quotients

Definitionally the same categories and functors as in Serre.Defs.
Here we focus on using the strict object maps; these copies
should be somewhat more amenable to rewriting.

We use `instance_reducible` to make these object reductions
available at instances transparency. When rewriting still fails,
one can try `erw` or `change`.
Also see Serre.Lift; `Strict.desc` here is a definitional copy
of a special case of `Serre.Descends.lower` there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.Serre.Strict

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (P : ObjectProperty C) [P.IsSerreClass] (R : ObjectProperty D) [R.IsSerreClass]

abbrev Cat := P.isoModSerre.Localization

@[instance_reducible]
def Q : C ⥤ Cat P :=
  { P.isoModSerre.Q with obj := fun X => ⟨⟨X⟩⟩ }

@[instance_reducible]
def rep (X : Cat P) : C := X.as.obj

instance : (Q P).IsLocalization P.isoModSerre :=
  inferInstanceAs (P.isoModSerre.Q.IsLocalization P.isoModSerre)
instance : PreservesFiniteLimits (Q P) :=
  inferInstanceAs (PreservesFiniteLimits P.isoModSerre.Q)
instance : PreservesFiniteColimits (Q P) :=
  inferInstanceAs (PreservesFiniteColimits P.isoModSerre.Q)
instance : (Q P).Additive := Functor.additive_of_preserves_binary_products _

lemma rep_obj (X : C) : rep P ((Q P).obj X) = X := rfl
lemma obj_rep (X : Cat P) : (Q P).obj (rep P X) = X := rfl


open ObjectProperty.SerreClassLocalization

lemma isZero_iff (X : C) : IsZero ((Q P).obj X) ↔ P X :=
  isZero_obj_iff (Q P) P X

lemma map_zero_iff {X Y : C} (f : X ⟶ Y) :
    (Q P).map f = 0 ↔ P (Abelian.image f) :=
  map_eq_zero_iff (Q P) P f

/-- Clear a denominator on the left. -/
lemma roof {X Y : C} (f : (Q P).obj X ⟶ (Q P).obj Y) :
    ∃ (Z : C) (s : Z ⟶ X) (g : Z ⟶ Y), P.isoModSerre s ∧ (Q P).map s ≫ f = (Q P).map g :=
  exists_roof P f

lemma inverts {X Y : C} (s : X ⟶ Y) (h : P.isoModSerre s) : IsIso ((Q P).map s) :=
  P.isoModSerre.Q_inverts s h

section

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ X, P X → R (F.obj X))

include h

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
lemma descends : P.isoModSerre.IsInvertedBy (F ⋙ Q R) :=
  inverts_of_kills _ _ (fun X hX => (isZero_iff R _).mpr (h X hX))

/-- Induced functor with strict object map. -/
@[instance_reducible]
def desc : Cat P ⥤ Cat R :=
  { Localization.Construction.lift (F ⋙ Q R) (descends P R F h) with
    obj := fun X => (Q R).obj (F.obj (rep P X)) }

instance : PreservesFiniteLimits (desc P R F h) :=
  inferInstanceAs (PreservesFiniteLimits (Localization.Construction.lift _ (descends P R F h)))
instance : PreservesFiniteColimits (desc P R F h) :=
  inferInstanceAs (PreservesFiniteColimits (Localization.Construction.lift _ (descends P R F h)))
instance : (desc P R F h).Additive := Functor.additive_of_preserves_binary_products _

lemma desc_obj (X : C) :
    (desc P R F h).obj ((Q P).obj X) = (Q R).obj (F.obj X) := rfl

lemma desc_map {X Y : C} (f : X ⟶ Y) :
    (desc P R F h).map ((Q P).map f) = (Q R).map (F.map f) :=
  lift_map P _ (descends P R F h) f

lemma fac : Q P ⋙ desc P R F h = F ⋙ Q R :=
  Localization.Construction.fac _ (descends P R F h)

end

section

variable {P} {E : Type*} [Category* E] (F G : Cat P ⥤ E)

lemma ext (h : Q P ⋙ F = Q P ⋙ G) : F = G :=
  Localization.Construction.uniq _ _ h

end

end BSD.SharedCat.Serre.Strict

end OAI.NumberTheory.BirchSwinnertonDyer
