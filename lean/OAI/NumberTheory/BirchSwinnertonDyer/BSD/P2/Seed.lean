module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack

/-!
# Input for extending comparisons from high twists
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

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

structure Txn.Seed (F : C ⥤ D) (τ : TMap T U)
    (r : RayData I A T) (s : RayData J B U)
    (X : Sh I T C) (Y : Sh J U D) where
  p : T → Prop
  hp : ∀ᶠ x in r.high, p x
  rays : τ.Rays r s
  weakX : r.IsWeak X
  weakY : s.IsWeak Y
  highX : r.ConcentratedHigh (RΓ X)
  conc {x : T} : p x → Concentrated Y (τ x)
  app {x : T} (hx : p x) : F.obj ((Γ X).obj x) ≅ (Γ Y).obj (τ x)
  naturality {x y : T} (hx : p x) (hy : p y) (h : x ≤ y) :
    F.map ((Γ X).map (homOfLE h)) ≫ (app hy).hom =
      (app hx).hom ≫ (Γ Y).map (homOfLE (τ.monotone h))

structure Stack.Seed (μ : BiAdd C D E) (τ : TMap₂ T U V)
    (r : RayData I A T) (s : RayData J B U) (t : RayData K H V)
    (X : Sh I T C) (Y : Sh J U D) (Z : Sh K V E) where
  p : T → Prop
  hp : ∀ᶠ x in r.high, p x
  q : U → Prop
  hq : ∀ᶠ y in s.high, q y
  rays_left (x) : (τ.left x).Rays s t
  rays_right (y) : (τ.right y).Rays r t
  weakX : r.IsWeak X
  weakY : s.IsWeak Y
  weakZ : t.IsWeak Z
  highX : r.ConcentratedHigh (RΓ X)
  highY : s.ConcentratedHigh (RΓ Y)
  conc {x y} : p x → q y → Concentrated Z (τ x y)
  exact_left {x} : p x →
    PreservesFiniteLimits (μ.left ((Γ X).obj x)) ∧
      PreservesFiniteColimits (μ.left ((Γ X).obj x))
  exact_right (y) :
    PreservesFiniteLimits (μ.right ((Γ Y).obj y)) ∧
      PreservesFiniteColimits (μ.right ((Γ Y).obj y))
  app {x y} (hx : p x) (hy : q y) :
    μ.obj ((Γ X).obj x) ((Γ Y).obj y) ≅ (Γ Z).obj (τ x y)
  naturality {x y x' y'} (hx : p x) (hy : q y) (hx' : p x') (hy' : q y')
      (h : x ≤ x') (k : y ≤ y') :
    μ.map ((Γ X).map (homOfLE h)) ((Γ Y).map (homOfLE k)) ≫ (app hx' hy').hom =
      (app hx hy).hom ≫ (Γ Z).map (homOfLE (τ.monotone h k))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
