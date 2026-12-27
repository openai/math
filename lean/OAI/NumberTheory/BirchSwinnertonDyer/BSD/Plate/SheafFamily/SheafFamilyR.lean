module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafFamily
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair.RPair

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory
namespace SheafFamily

universe v v' u u'

variable {C : Type u} {C' : Type u'}
  [Category.{v} C] [Category.{v'} C']
  {F G H : C ⥤ TopCat.{0}}
  {α : Base G F} {β : Base H G}
  {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S} {i j : ℤ}
  {T : SheafFamily F}
  {K L : C' ⥤ C}

section
variable (T)

/-- Functorial resolution of a sheaf family. -/
@[instance_reducible] def derived : SheafFamily F where
  obj X := (T.obj X).R
  pull f := (T.pull f).R
  pull_id X x s := by
    have h := congrArg Sheaf.Map.R (T.rebase_pull_id X)
    rw [Sheaf.Map.R_rebase, Sheaf.Map.R_id] at h
    exact (Sheaf.Map.rebase_eq_iff ..).1 h x s
  pull_comp f g x s := by
    have h := congrArg Sheaf.Map.R (T.rebase_pull_comp f g)
    rw [Sheaf.Map.R_rebase, Sheaf.Map.R_comp] at h
    exact (Sheaf.Map.rebase_eq_iff ..).1 h x s

/-- Derived sections theory. -/
abbrev rTh : Theory C := T.derived.ΓTh

theorem derived_obj (X) : T.derived.obj X = (T.obj X).R := rfl

theorem derived_pull {X Y} (f : X ⟶ Y) : T.derived.pull f = (T.pull f).R := rfl

theorem rTh_obj (X) : T.rTh.obj X = (T.obj X).RΓ := rfl

theorem rTh_pull {X Y} (f : X ⟶ Y) : T.rTh.pull f = (T.pull f).RΓ := rfl

theorem pre_derived (K : C' ⥤ C) : (T.pre K).derived = T.derived.pre K := rfl

theorem pre_rTh (K : C' ⥤ C) : (T.pre K).rTh = T.rTh.pre K := rfl

@[instance_reducible] def unitTo : T.Hom T.derived where
  app X := (T.obj X).η
  natural _ _ _ := (Sheaf.Map.R_η _ _ _).symm

abbrev unitToTh : T.ΓTh.Hom T.rTh := T.unitTo.ΓTh

theorem unitTo_app (X) : T.unitTo.app X = (T.obj X).η := rfl

theorem unitToTh_app (X) : T.unitToTh.app X = (T.obj X).η.Γ := rfl

theorem pre_unitTo (K : C' ⥤ C) : (T.pre K).unitTo = T.unitTo.pre K := rfl

theorem pre_unitToTh (K : C' ⥤ C) : (T.pre K).unitToTh = T.unitToTh.pre K := rfl

variable [∀ X x, Module R ((T.obj X).stalk x)] [T.Linear R]

instance derived_module (X x) : Module R ((T.derived.obj X).stalk x) :=
  (inferInstance : Module R ((T.obj X).R.stalk x))

theorem derived_linear : T.derived.Linear R where
  obj X := (inferInstance : (T.obj X).R.Linear R)
  pull f := (T.pull_linear R f).R

instance {n : ∀ X x, Module R ((T.derived.obj X).stalk x)}
    [e : Sheaf.Same (derived_module T) n] : @Linear _ _ _ T.derived R _ n := by
  obtain rfl := e.eq
  exact T.derived_linear

variable (R)

theorem unitTo_linear : T.unitTo.Linear R := fun X => (T.obj X).η_linear R

theorem unitToTh_linear : T.unitToTh.Linear R := (T.unitTo_linear R).ΓTh
end

namespace Map

variable {U : SheafFamily G} {V : SheafFamily H}

private theorem family_ext {u v : T.Map α U i} (h : ∀ X, u.app X = v.app X) : u = v :=
  ext fun X x a => by rw [h X]

section
variable (u : T.Map α U i)

/-- Functorial resolution of maps. -/
@[instance_reducible] def derived : T.derived.Map α U.derived i where
  app X := (u.app X).R
  natural f x s := by
    have h := congrArg Sheaf.Map.R (u.rebase_natural f)
    rw [Sheaf.Map.R_rebase, Sheaf.Map.R_composeRight, Sheaf.Map.R_composeLeft] at h
    exact (Sheaf.Map.rebase_eq_iff ..).1 h x s

abbrev rTh : T.rTh.Hom U.rTh i := u.derived.ΓTh

theorem derived_app (X) : u.derived.app X = (u.app X).R := rfl

theorem rTh_app (X) : u.rTh.app X = (u.app X).RΓ := rfl

theorem pre_derived (K : C' ⥤ C) : (u.pre K).derived = u.derived.pre K := rfl

theorem pre_rTh (K : C' ⥤ C) : (u.pre K).rTh = u.rTh.pre K := rfl

theorem derived_unitTo (X x a) :
    u.derived.app X x (T.unitTo.app X _ a) = U.unitTo.app X x (u.app X x a) :=
  (u.app X).R_η x a

theorem rTh_unitToTh (X s) :
    u.rTh.app X (T.unitToTh.app X s) = U.unitToTh.app X (u.ΓTh.app X s) :=
  (u.app X).RΓ_η s

end

theorem cast_derived (u : T.Map α U i) (e : i = j) : (u.cast e).derived = u.derived.cast e :=
  family_ext fun X => Sheaf.Map.R_cast (u.app X) e

theorem compose_derived (v : U.Map β V j) (u : T.Map α U i) :
    (v.compose u).derived = v.derived.compose u.derived :=
  family_ext fun X => Sheaf.Map.R_compose (v.app X) (u.app X)

theorem composeLeft_derived (v : U.Map β V) (u : T.Map α U i) :
    (v.composeLeft u).derived = v.derived.composeLeft u.derived :=
  family_ext fun X => Sheaf.Map.R_composeLeft (v.app X) (u.app X)

theorem composeRight_derived (v : U.Map β V j) (u : T.Map α U) :
    (v.composeRight u).derived = v.derived.composeRight u.derived :=
  family_ext fun X => Sheaf.Map.R_composeRight (v.app X) (u.app X)

theorem comp_derived (v : U.Map β V) (u : T.Map α U) :
    (v.comp u).derived = v.derived.comp u.derived :=
  family_ext fun X => Sheaf.Map.R_comp (v.app X) (u.app X)

theorem cast_rTh (u : T.Map α U i) (e : i = j) : (u.cast e).rTh = u.rTh.cast e :=
  congrArg ΓTh (cast_derived u e)

theorem compose_rTh (v : U.Map β V j) (u : T.Map α U i) :
    (v.compose u).rTh = v.rTh.compose u.rTh :=
  congrArg ΓTh (compose_derived v u)

theorem composeLeft_rTh (v : U.Map β V) (u : T.Map α U i) :
    (v.composeLeft u).rTh = v.rTh.composeLeft u.rTh :=
  congrArg ΓTh (composeLeft_derived v u)

theorem composeRight_rTh (v : U.Map β V j) (u : T.Map α U) :
    (v.composeRight u).rTh = v.rTh.composeRight u.rTh :=
  congrArg ΓTh (composeRight_derived v u)

theorem comp_rTh (v : U.Map β V) (u : T.Map α U) :
    (v.comp u).rTh = v.rTh.comp u.rTh :=
  congrArg ΓTh (comp_derived v u)

namespace Semilinear

variable {u : T.Map α U i}
  [∀ X x, Module R ((T.obj X).stalk x)] [T.Linear R]
  [∀ X x, Module S ((U.obj X).stalk x)] [U.Linear S]

theorem derived (hu : u.Semilinear σ) : u.derived.Semilinear σ := fun X => (hu X).R

theorem rTh (hu : u.Semilinear σ) : u.rTh.Semilinear σ := hu.derived.ΓTh

end Semilinear
end Map

variable (T)

theorem id_derived : T.id.derived = T.derived.id :=
  Map.family_ext fun X => Sheaf.Map.R_id (T.obj X)

theorem id_rTh : T.id.rTh = T.rTh.id :=
  congrArg Map.ΓTh T.id_derived

theorem nat_derived (η : K ⟶ L) : (T.nat η).derived = T.derived.nat η := rfl

theorem nat_rTh (η : K ⟶ L) : (T.nat η).rTh = T.rTh.nat η := rfl

/-! ### Lifting commutative squares -/

namespace Map

variable {T} {T' : SheafFamily F} {U U' : SheafFamily G}

/-- Lift a commutative square. -/
theorem rTh_sq {f : T.Map α U} {f' : T'.Map α U'}
    {u : T.Hom T'} {v : U.Hom U'} (h : v.comp f = f'.comp u) :
    v.rTh.comp f.rTh = f'.rTh.comp u.rTh :=
  (comp_rTh v f).symm.trans <| (congrArg rTh h).trans (comp_rTh f' u)

theorem rTh_sq' {f : T.Map α U} {f' : T'.Map α U'}
    {u : T.Hom T'} {v : U.Hom U'} (h : f'.comp u = v.comp f) :
    f'.rTh.comp u.rTh = v.rTh.comp f.rTh :=
  (rTh_sq h.symm).symm

/-- Lift a commutative square whose top row is sheaf-induced and bottom row arbitrary
(direction of vertical arrows points up). -/
theorem rTh_sq_ΓTh {A B : Theory C} {f : T.Map α U}
    {u : A.Hom T.ΓTh} {v : B.Hom U.ΓTh} {g : A.Hom B}
    (h : f.ΓTh.comp u = v.comp g) :
    f.rTh.comp (T.unitToTh.comp u) = (U.unitToTh.comp v).comp g :=
  calc
    _ = U.unitToTh.comp (f.ΓTh.comp u) :=
      Theory.Hom.ext fun X x => f.rTh_unitToTh X (u.app X x)
    _ = _ := congrArg (U.unitToTh.comp ·) h

end Map

/-! ### Pairings -/

namespace Pair

variable {T} {U V : SheafFamily F}

section
variable (p : T.Pair U V)

@[instance_reducible] def derived : T.derived.Pair U.derived V.derived where
  app X := (p.app X).R
  natural {X Y} f := (p.app Y).R_natural₀ (p.app X)
    (T.pull f) (U.pull f) (V.pull f) (p.natural f)

abbrev rTh : T.rTh.Pair U.rTh V.rTh := p.derived.ΓTh

theorem derived_app (X) : p.derived.app X = (p.app X).R := rfl

theorem rTh_app (X) : p.rTh.app X = (p.app X).RΓ := rfl

theorem pre_derived (K : C' ⥤ C) : (p.pre K).derived = p.derived.pre K := rfl

theorem pre_rTh (K : C' ⥤ C) : (p.pre K).rTh = p.rTh.pre K := rfl

theorem commSq_unitTo : p.CommSq p.derived T.unitTo U.unitTo V.unitTo :=
  fun X x a b => ((p.app X).R_η x a b).symm

theorem commSq_unitToTh :
    p.ΓTh.CommSq p.rTh T.unitToTh U.unitToTh V.unitToTh :=
  p.commSq_unitTo.ΓTh

end

variable {p : T.Pair U V}

namespace Bilinear

variable [∀ X x, Module R ((T.obj X).stalk x)]
    [∀ X x, Module R ((U.obj X).stalk x)]
    [∀ X x, Module R ((V.obj X).stalk x)]
    [T.Linear R] [U.Linear R] [V.Linear R]

theorem derived (hp : p.Bilinear R) : p.derived.Bilinear R := fun X => (hp X).R

theorem rTh (hp : p.Bilinear R) : p.rTh.Bilinear R := hp.derived.ΓTh

end Bilinear

namespace CommSq

variable {T' U' V' : SheafFamily G} {q : T'.Pair U' V'}
  {u : T.Map α T'} {v : U.Map α U'} {w : V.Map α V'}

theorem derived (h : p.CommSq q u v w) :
    p.derived.CommSq q.derived u.derived v.derived w.derived :=
  fun X => (p.app X).R_natural₀ (q.app X) (u.app X) (v.app X) (w.app X) (h X)

theorem rTh (h : p.CommSq q u v w) :
    p.rTh.CommSq q.rTh u.rTh v.rTh w.rTh :=
  h.derived.ΓTh

end CommSq

theorem rTh_assoc {T' U' V' : SheafFamily F}
    (p : T.Pair U V) (q : V.Pair T' V') (r : T.Pair U' V') (s : U.Pair T' U')
    (h : ∀ X x a b c, q.app X x (p.app X x a b) c = r.app X x a (s.app X x b c)) (X a b c) :
    q.rTh.app X (p.rTh.app X a b) c = r.rTh.app X a (s.rTh.app X b c) :=
  (p.app X).RΓ_assoc (q.app X) (r.app X) (s.app X) (h X) a b c

theorem rTh_natural {T' U' V' : SheafFamily G} {k : ℤ}
    (p : T.Pair U V) (q : T'.Pair U' V')
    (u : T.Map α T' i) (v : U.Map α U' j) (w : V.Map α V' k) (e : i + j = k)
    (h : ∀ X x a b, w.app X x (p.app X _ a b) =
      q.app X x (u.app X x (((T.obj X).stalk _).par j a)) (v.app X x b))
    (X a b) :
    w.rTh.app X (p.rTh.app X a b) =
      q.rTh.app X (u.rTh.app X ((T.rTh.obj X).par j a)) (v.rTh.app X b) :=
  (p.app X).RΓ_natural (q.app X) (u.app X) (v.app X) (w.app X) e (h X) a b

end Pair
end SheafFamily
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
