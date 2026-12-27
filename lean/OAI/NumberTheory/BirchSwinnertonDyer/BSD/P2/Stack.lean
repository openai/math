module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap2
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

/-!
# External products of matrix sheaves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

/-- External product comparison. -/
structure Stack (μ : BiAdd C D E) (τ : TMap₂ T U V)
    (X : Sh I T C) (Y : Sh J U D) (Z : Sh K V E) where
  app (x : T) (y : U) :
    μ.obj ((Γ X).obj x) ((Γ Y).obj y) ≅ (Γ Z).obj (τ x y)
  naturality {x x' : T} {y y' : U} (h : x ≤ x') (k : y ≤ y') :
    μ.map ((Γ X).map (homOfLE h)) ((Γ Y).map (homOfLE k)) ≫ (app x' y').hom =
      (app x y).hom ≫ (Γ Z).map (homOfLE (τ.monotone h k))
  conc {x : T} {y : U} : Concentrated X x → Concentrated Y y → Concentrated Z (τ x y)

namespace Stack

variable {μ : BiAdd C D E} {τ : TMap₂ T U V} {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable (S : Stack μ τ X Y Z)

attribute [reassoc] naturality

@[ext]
theorem ext {S S' : Stack μ τ X Y Z} (h : ∀ x y, S.app x y = S'.app x y) : S = S' := by
  cases S; cases S'; congr; exact funext fun x => funext (h x)

def flip : Stack μ.flip τ.flip Y X Z where
  app y x := S.app x y
  naturality h k := S.naturality k h
  conc hy hx := S.conc hx hy

@[simp] lemma flip_app (y x) : S.flip.app y x = S.app x y := rfl

def left {x : T} (hx : Concentrated X x) :
    Txn (μ.left ((Γ X).obj x)) (τ.left x) Y Z where
  app y := S.app x y
  naturality h := by simpa using S.naturality (le_refl x) h
  conc hy := S.conc hx hy

def right {y : U} (hy : Concentrated Y y) :
    Txn (μ.right ((Γ Y).obj y)) (τ.right y) X Z :=
  S.flip.left hy

@[simp] lemma left_app {x} (hx : Concentrated X x) (y) : (S.left hx).app y = S.app x y := rfl
@[simp] lemma right_app {y} (hy : Concentrated Y y) (x) : (S.right hy).app x = S.app x y := rfl

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
