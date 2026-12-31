module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# A small interface for the many additive, abelian and monoidal categories

This file: the additive core. We use a custom lightweight bundle for performance,
universe & choice control and definitional equalities. Bridges to Mathlib's CategoryTheory
are in separate modules; users do not need them to work abstractly.

* `C : Ac` an additive category (with chosen zero and binary biproduct).
* `Mor X Y` morphisms between objects `X Y : C`.
* `aid X` and `f ≫ₐ g` (open scoped `OAI.NumberTheory.Langlands.Ac`) are identity and diagrammatic
  composition.
* `0 : C`, `bip X Y`, `bip.inl`, `bip.fst`, etc.
* `IsoA X Y` isomorphisms.
* `AF C D` additive functors.
* `AT F G` natural transformations.
-/

@[expose] public section

universe u v w

namespace OAI.NumberTheory.Langlands

/-- A small additive category, bundled with a choice of zero and binary biproduct.
User-facing API: don't use these projections; use `Ac.Obj`, `Mor`, etc. below. -/
structure Ac : Type (u + 1) where
  Carrier : Type u
  Hom : Carrier → Carrier → Type u
  [group (X Y : Carrier) : AddCommGroup (Hom X Y)]
  id : ∀ X, Hom X X
  seq : {X Y Z : Carrier} → Hom X Y → Hom Y Z → Hom X Z
  id_seq : ∀ {X Y} (f : Hom X Y), seq (id _) f = f
  seq_id : ∀ {X Y} (f : Hom X Y), seq f (id _) = f
  seq_assoc : ∀ {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    seq (seq f g) h = seq f (seq g h)
  add_seq : ∀ {X Y Z} (f f' : Hom X Y) (g : Hom Y Z), seq (f + f') g = seq f g + seq f' g
  seq_add : ∀ {X Y Z} (f : Hom X Y) (g g' : Hom Y Z), seq f (g + g') = seq f g + seq f g'
  zero : Carrier
  id_zero : id zero = 0
  plus : Carrier → Carrier → Carrier
  fst : ∀ {X Y}, Hom (plus X Y) X
  snd : ∀ {X Y}, Hom (plus X Y) Y
  inl : ∀ {X Y}, Hom X (plus X Y)
  inr : ∀ {X Y}, Hom Y (plus X Y)
  inl_fst : ∀ X Y, seq (@inl X Y) fst = id _
  inl_snd : ∀ X Y, seq (@inl X Y) snd = 0
  inr_fst : ∀ X Y, seq (@inr X Y) fst = 0
  inr_snd : ∀ X Y, seq (@inr X Y) snd = id _
  total : ∀ X Y, seq fst inl + seq snd inr = id (plus X Y)

/-- Objects of `C`. -/
def Ac.Obj (C : Ac) : Type _ := C.Carrier
instance : CoeSort Ac (Type _) := ⟨Ac.Obj⟩

variable {C : Ac} {X Y Z W : C}

/-- Morphisms in `C`. -/
def Mor (X Y : C) : Type _ := C.Hom X Y

instance : AddCommGroup (Mor X Y) := C.group _ _

/-- Identity morphism. -/
def aid (X : C) : Mor X X := C.id _

/-- Diagrammatic composition. -/
def Mor.seq (f : Mor X Y) (g : Mor Y Z) : Mor X Z := C.seq f g

namespace Ac
scoped infixr:80 " ≫ₐ " => Mor.seq

end Ac

open scoped Ac

namespace Mor

@[simp] theorem aid_seq (f : Mor X Y) : aid X ≫ₐ f = f := C.id_seq f
@[simp] theorem seq_aid (f : Mor X Y) : f ≫ₐ aid Y = f := C.seq_id f
@[simp] theorem seq_assoc (f : Mor X Y) (g : Mor Y Z) (h : Mor Z W) :
    (f ≫ₐ g) ≫ₐ h = f ≫ₐ g ≫ₐ h := C.seq_assoc f g h

-- Not simp: distribution can blow up.
theorem add_seq (f f' : Mor X Y) (g : Mor Y Z) :
    (f + f') ≫ₐ g = f ≫ₐ g + f' ≫ₐ g := C.add_seq f f' g

theorem seq_add (f : Mor X Y) (g g' : Mor Y Z) :
    f ≫ₐ (g + g') = f ≫ₐ g + f ≫ₐ g' := C.seq_add f g g'

@[simp] theorem zero_seq (X) (g : Mor Y Z) : (0 : Mor X Y) ≫ₐ g = 0 :=
  (add_left_cancel ((add_seq (0 : Mor X Y) 0 g).symm.trans (by simp)))

@[simp] theorem seq_zero (f : Mor X Y) (Z) : f ≫ₐ (0 : Mor Y Z) = 0 :=
  (add_left_cancel ((seq_add f (0 : Mor Y Z) 0).symm.trans (by simp)))

end Mor

instance : Zero C := ⟨C.zero⟩
theorem Mor.aid_zero (C : Ac) : aid (0 : C) = 0 := C.id_zero

/-- Chosen binary biproduct. -/
@[instance_reducible] def bip (X Y : C) : C := C.plus X Y

namespace bip

def fst : Mor (bip X Y) X := C.fst
def snd : Mor (bip X Y) Y := C.snd
def inl : Mor X (bip X Y) := C.inl
def inr : Mor Y (bip X Y) := C.inr

@[simp] theorem inl_fst (X Y : C) :
    (inl : Mor X (bip X Y)) ≫ₐ fst = aid X := C.inl_fst X Y
@[simp] theorem inl_snd (X Y : C) :
    (inl : Mor X (bip X Y)) ≫ₐ snd = 0 := C.inl_snd X Y
@[simp] theorem inr_fst (X Y : C) :
    (inr : Mor Y (bip X Y)) ≫ₐ fst = 0 := C.inr_fst X Y
@[simp] theorem inr_snd (X Y : C) :
    (inr : Mor Y (bip X Y)) ≫ₐ snd = aid Y := C.inr_snd X Y
@[simp] theorem total (X Y : C) :
    fst ≫ₐ inl + snd ≫ₐ inr = aid (bip X Y) := C.total X Y

def lift (f : Mor X Y) (g : Mor X Z) : Mor X (bip Y Z) :=
  f ≫ₐ inl + g ≫ₐ inr
def desc (f : Mor Y X) (g : Mor Z X) : Mor (bip Y Z) X :=
  fst ≫ₐ f + snd ≫ₐ g
def map (f : Mor X Y) (g : Mor Z W) : Mor (bip X Z) (bip Y W) :=
  lift (fst ≫ₐ f) (snd ≫ₐ g)

end bip

/-- Isomorphisms. -/
structure IsoA (X Y : C) where
  hom : Mor X Y
  inv : Mor Y X
  hom_inv : hom ≫ₐ inv = aid X
  inv_hom : inv ≫ₐ hom = aid Y

attribute [simp] IsoA.hom_inv IsoA.inv_hom

namespace IsoA

@[simp] theorem hom_inv_seq (e : IsoA X Y) (f : Mor X Z) :
    e.hom ≫ₐ e.inv ≫ₐ f = f := by rw [← Mor.seq_assoc, hom_inv, Mor.aid_seq]

@[simp] theorem inv_hom_seq (e : IsoA X Y) (f : Mor Y Z) :
    e.inv ≫ₐ e.hom ≫ₐ f = f := by rw [← Mor.seq_assoc, inv_hom, Mor.aid_seq]

def refl (X : C) : IsoA X X := ⟨aid X, aid X, by simp, by simp⟩
def symm (e : IsoA X Y) : IsoA Y X := ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩
def trans (e : IsoA X Y) (e' : IsoA Y Z) : IsoA X Z :=
  ⟨e.hom ≫ₐ e'.hom, e'.inv ≫ₐ e.inv, by simp, by simp⟩

end IsoA

/-- An additive functor. -/
structure AF (C : Ac.{u}) (D : Ac.{v}) where
  obj : C → D
  map : ∀ {X Y}, Mor X Y → Mor (obj X) (obj Y)
  map_aid : ∀ X, map (aid X) = aid (obj X)
  map_seq : ∀ {X Y Z} (f : Mor X Y) (g : Mor Y Z), map (f ≫ₐ g) = map f ≫ₐ map g
  map_add : ∀ {X Y} (f g : Mor X Y), map (f + g) = map f + map g

variable {D : Ac} {E : Ac}

instance : CoeFun (AF C D) (fun _ => C → D) := ⟨AF.obj⟩
attribute [simp] AF.map_aid AF.map_seq AF.map_add

namespace AF

@[instance_reducible] def id (C : Ac) : AF C C :=
  ⟨fun X => X, fun f => f, by intros; rfl, by intros; rfl, by intros; rfl⟩

@[instance_reducible] def seq (F : AF C D) (G : AF D E) : AF C E :=
  ⟨fun X => G (F X), fun f => G.map (F.map f), by simp, by simp, by simp⟩

def iso (F : AF C D) (e : IsoA X Y) : IsoA (F X) (F Y) :=
  ⟨F.map e.hom, F.map e.inv, by rw [← map_seq]; simp, by rw [← map_seq]; simp⟩

end AF

/-- Natural transformation. -/
structure AT (F G : AF C D) where
  app : ∀ X, Mor (F X) (G X)
  natural : ∀ {X Y} (f : Mor X Y), F.map f ≫ₐ app Y = app X ≫ₐ G.map f

/-- Natural isomorphism. -/
structure AI (F G : AF C D) where
  app : ∀ X, IsoA (F X) (G X)
  natural : ∀ {X Y} (f : Mor X Y), F.map f ≫ₐ (app Y).hom = (app X).hom ≫ₐ G.map f

end OAI.NumberTheory.Langlands
