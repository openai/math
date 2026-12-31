module

public import OAI.NumberTheory.Langlands.Ac
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Logic.Function.ULift

/-!
# Products of additive categories

Objects are (semireducibly) functions; morphisms wrap functions (so element
application can still work). Use `X i`, `f.coord i`, or the evaluation functor
`Ac.eval C i`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u v

variable {I : Type u}

/-- Product of additive categories. -/
@[instance_reducible]
def Ac.pi (C : I → Ac.{v}) : Ac where
  Carrier := ∀ i, C i
  Hom X Y := ULift.{0} (∀ i, Mor (X i) (Y i))
  id _ := ⟨fun _ => aid _⟩
  seq f g := ⟨fun i => f.down i ≫ₐ g.down i⟩
  id_seq _ := ULift.down_injective (funext fun _ => Mor.aid_seq _)
  seq_id _ := ULift.down_injective (funext fun _ => Mor.seq_aid _)
  seq_assoc _ _ _ := ULift.down_injective (funext fun _ => Mor.seq_assoc ..)
  add_seq _ _ _ := ULift.down_injective (funext fun _ => Mor.add_seq ..)
  seq_add _ _ _ := ULift.down_injective (funext fun _ => Mor.seq_add ..)
  zero := fun _ => 0
  id_zero := ULift.down_injective (funext fun _ => Mor.aid_zero _)
  plus X Y := fun i => bip (X i) (Y i)
  fst := ⟨fun _ => bip.fst⟩
  snd := ⟨fun _ => bip.snd⟩
  inl := ⟨fun _ => bip.inl⟩
  inr := ⟨fun _ => bip.inr⟩
  inl_fst _ _ := ULift.down_injective (funext fun _ => bip.inl_fst ..)
  inl_snd _ _ := ULift.down_injective (funext fun _ => bip.inl_snd ..)
  inr_fst _ _ := ULift.down_injective (funext fun _ => bip.inr_fst ..)
  inr_snd _ _ := ULift.down_injective (funext fun _ => bip.inr_snd ..)
  total _ _ := ULift.down_injective (funext fun _ => bip.total ..)

variable {C : I → Ac.{v}} {X Y Z : Ac.pi C}

/-- Construct an object of a product category. -/
@[instance_reducible]
def Ac.piObj (x : ∀ i, C i) : Ac.pi C := x

/-- Construct a morphism in a product category. -/
def Ac.piMor (f : ∀ i, Mor (X i) (Y i)) : Mor X Y := ⟨f⟩

/-- Coordinate of a morphism in a product category. -/
def Mor.coord (f : Mor X Y) (i : I) : Mor (X i) (Y i) := ULift.down f i

theorem Mor.pi_ext {f g : Mor X Y} (h : ∀ i, f.coord i = g.coord i) : f = g :=
  ULift.down_injective (funext h)

@[simp] theorem Mor.piMor_coord (f : ∀ i, Mor (X i) (Y i)) (i : I) :
    (Ac.piMor f).coord i = f i := rfl

@[simp] theorem Mor.aid_coord (X : Ac.pi C) (i : I) :
    (aid X).coord i = aid (X i) := rfl

@[simp] theorem Mor.seq_coord (f : Mor X Y) (g : Mor Y Z) (i : I) :
    (f ≫ₐ g).coord i = f.coord i ≫ₐ g.coord i := rfl

@[simp] theorem Mor.zero_coord (X Y : Ac.pi C) (i : I) :
    (0 : Mor X Y).coord i = 0 := rfl

@[simp] theorem Mor.add_coord (f g : Mor X Y) (i : I) :
    (f+g).coord i = f.coord i + g.coord i := rfl

def Ac.piIso (e : ∀ i, IsoA (X i) (Y i)) : IsoA X Y where
  hom := Ac.piMor fun i => (e i).hom
  inv := Ac.piMor fun i => (e i).inv
  hom_inv := Mor.pi_ext fun i => (e i).hom_inv
  inv_hom := Mor.pi_ext fun i => (e i).inv_hom

/-- Evaluation functor at a coordinate. -/
@[instance_reducible]
def Ac.eval (C : I → Ac) (i : I) : AF (Ac.pi C) (C i) where
  obj X := X i
  map f := f.coord i
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

/-- Functor into a product. -/
@[instance_reducible]
def AF.pi {D : Ac} (F : ∀ i, AF D (C i)) : AF D (Ac.pi C) where
  obj X := Ac.piObj fun i => F i X
  map f := Ac.piMor fun i => (F i).map f
  map_aid X := Mor.pi_ext fun i => (F i).map_aid X
  map_seq f g := Mor.pi_ext fun i => (F i).map_seq f g
  map_add f g := Mor.pi_ext fun i => (F i).map_add f g

@[instance_reducible]
def AF.piMap {D : I → Ac} (F : ∀ i, AF (C i) (D i)) : AF (Ac.pi C) (Ac.pi D) :=
  AF.pi fun i => (Ac.eval C i).seq (F i)

end OAI.NumberTheory.Langlands
