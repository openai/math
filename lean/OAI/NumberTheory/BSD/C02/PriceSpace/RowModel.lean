module

public import OAI.NumberTheory.BSD.C02.Mat
public import Mathlib.Algebra.Group.Subgroup.Map

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

universe u
variable {I : Type u} {K : Type} [Field K]

structure RowModel (a : Atmos I K) where
  V : Row I → Type (max 1 u)
  [group : ∀ A, AddCommGroup (V A)]
  map {A B} : Mat a B A → V A →+ V B
  one_map {A} (x : V A) : map 1 x = x
  mul_map {A B C} (g : Mat a C B) (f : Mat a B A) (x : V A) :
    map (g * f) x = map g (map f x)
  add_map {A B} (f g : Mat a B A) (x : V A) :
    map (f + g) x = map f x + map g x

attribute [instance] RowModel.group
attribute [simp] RowModel.one_map

namespace RowModel

variable {a : Atmos I K} (F : RowModel a) {A B C D : Row I}

abbrev Sub (A : Row I) := AddSubgroup (F.V A)

def im (f : Mat a B A) (X : F.Sub A) : F.Sub B := X.map (F.map f)

def pre (f : Mat a B A) (Y : F.Sub B) : F.Sub A := Y.comap (F.map f)

abbrev inl : F.V A →+ F.V (A+B) := F.map (Mat.inl a A B)
abbrev inr : F.V B →+ F.V (A+B) := F.map (Mat.inr a A B)
abbrev fst : F.V (A+B) →+ F.V A := F.map (Mat.fst a A B)
abbrev snd : F.V (A+B) →+ F.V B := F.map (Mat.snd a A B)

def pair (x : F.V A) (y : F.V B) : F.V (A+B) := F.inl x + F.inr y

/-- Coordinate-wise sum of two subgroups. -/
def sum (X : F.Sub A) (Y : F.Sub B) : F.Sub (A+B) :=
  F.pre (Mat.fst a A B) X ⊓ F.pre (Mat.snd a A B) Y

abbrev pr : F.Sub (A+B) → F.Sub A := F.im (Mat.fst a A B)
abbrev res : F.Sub (A+B) → F.Sub B := F.pre (Mat.inr a A B)

abbrev act (g : Change a A B) : F.Sub A → F.Sub B := F.im g.hom

@[simp] theorem mem_im (f : Mat a B A) (X : F.Sub A) (y : F.V B) :
    y ∈ F.im f X ↔ ∃ x ∈ X, F.map f x = y := Iff.rfl

@[simp] theorem mem_pre (f : Mat a B A) (Y : F.Sub B) (x : F.V A) :
    x ∈ F.pre f Y ↔ F.map f x ∈ Y := Iff.rfl

@[simp] theorem mem_sum (X : F.Sub A) (Y : F.Sub B) (z : F.V (A+B)) :
    z ∈ F.sum X Y ↔ F.fst z ∈ X ∧ F.snd z ∈ Y := Iff.rfl


/-- Invariance under scalar matrices of cost ≤ 0. -/
def Stable (X : F.Sub A) : Prop :=
  ∀ {c : I → K} (h : a.Weigh c 0), F.im (Mat.scalar A h) X ≤ X

end RowModel
end OAI.NumberTheory.BSD.C02
