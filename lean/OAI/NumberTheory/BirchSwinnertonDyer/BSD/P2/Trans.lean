module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack

/-!
# Transaction compatibility at two twists
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {I' : Type*} [Finite I'] [LinearOrder I']
  {T' : Type*} [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
variable {J' : Type*} [Finite J'] [LinearOrder J']
  {U' : Type*} [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
variable {K' : Type*} [Finite K'] [LinearOrder K']
  {V' : Type*} [AddCommGroup V'] [Preorder V'] [IsOrderedAddMonoid V']

variable {τ : TMap₂ T U V} {σ : TMap₂ T' U' V'}
variable {α : TMap T T'} {β : TMap U U'} {γ : TMap V V'}
variable {x : T} {y : U} {z : V} {x' : T'} {y' : U'} {z' : V'}
variable {P Q R : Type*} [Category* P] [Abelian P]
  [Category* Q] [Abelian Q]
  [Category* R] [Abelian R]
variable {P' Q' R' : Type*} [Category* P'] [Abelian P']
  [Category* Q'] [Abelian Q']
  [Category* R'] [Abelian R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'}
variable {sq : μ.Compare ν i j k}
variable {X : Sh I T P}
variable {Y : Sh J U Q}
variable {Z : Sh K V R}
variable {X' : Sh I' T' P'}
variable {Y' : Sh J' U' Q'}
variable {Z' : Sh K' V' R'}

variable {S : Stack μ τ X Y Z} {S' : Stack ν σ X' Y' Z'}
variable {p : Txn i α X X'} {q : Txn j β Y Y'}
  {w : Txn k γ Z Z'}

namespace Txn

variable (p)

def into (a : α x ≤ x') : i.obj ((Γ X).obj x) ⟶ (Γ X').obj x' :=
  (p.app x).hom ≫ (Γ X').map (homOfLE a)

@[simp] lemma into_self (x : T) : p.into (le_refl (α x)) = (p.app x).hom := by
  simp [into]

lemma iso_into (a : α x = x') : IsIso (p.into a.le) := by
  cases a; rw [into_self]; infer_instance

@[reassoc]
lemma into_post {v : T'} (a : α x ≤ x') (b : x' ≤ v) :
    p.into a ≫ (Γ X').map (homOfLE b) = p.into (a.trans b) := by
  simp [into, ← (Γ X').map_comp]

@[reassoc]
lemma into_pre {v : T} (a : v ≤ x) (b : α x ≤ x') :
    i.map ((Γ X).map (homOfLE a)) ≫ p.into b = p.into ((α.monotone a).trans b) := by
  rw [into, p.naturality_assoc, ← (Γ X').map_comp, into]
  rfl

end Txn

namespace Stack

section

variable (S)

def into (a : τ x y ≤ z) :
    μ.obj ((Γ X).obj x) ((Γ Y).obj y) ⟶ (Γ Z).obj z :=
  (S.app x y).hom ≫ (Γ Z).map (homOfLE a)

@[simp] lemma into_self (x : T) (y : U) : S.into (le_refl (τ x y)) = (S.app x y).hom := by
  simp [into]

lemma iso_into (a : τ x y = z) : IsIso (S.into a.le) := by
  cases a; rw [into_self]; infer_instance

@[reassoc]
lemma into_post {v : V} (a : τ x y ≤ z) (b : z ≤ v) :
    S.into a ≫ (Γ Z).map (homOfLE b) = S.into (a.trans b) := by
  simp [into, ← (Γ Z).map_comp]

@[reassoc]
lemma into_pre {u : T} {v : U} (a : u ≤ x) (b : v ≤ y) (c : τ x y ≤ z) :
    μ.map ((Γ X).map (homOfLE a)) ((Γ Y).map (homOfLE b)) ≫ S.into c =
      S.into ((τ.monotone a b).trans c) := by
  rw [into, S.naturality_assoc, ← (Γ Z).map_comp, into]
  rfl

end

/-- Compatibility at one pair of twists. -/
structure TransAt (S : Stack μ τ X Y Z) (S' : Stack ν σ X' Y' Z')
    (p : Txn i α X X') (q : Txn j β Y Y') (w : Txn k γ Z Z')
    (sq : μ.Compare ν i j k) (x : T) (y : U) : Prop where
  twist : γ (τ x y) ≤ σ (α x) (β y)
  comm :
    ν.map (p.app x).hom (q.app y).hom ≫ (S'.app (α x) (β y)).hom =
      (sq.app _ _).hom ≫ k.map (S.app x y).hom ≫ w.into twist

attribute [reassoc] TransAt.comm

@[reassoc]
lemma TransAt.into (h : S.TransAt S' p q w sq x y)
    (a : α x ≤ x') (b : β y ≤ y') (c : γ z ≤ z')
    (d : τ x y ≤ z) (e : σ x' y' ≤ z') :
    ν.map (p.into a) (q.into b) ≫ S'.into e =
      (sq.app _ _).hom ≫ k.map (S.into d) ≫ w.into c := by
  rw [Txn.into, Txn.into, ← ν.comp_map_assoc, into_pre,
    Stack.into, h.comm_assoc, w.into_post,
    Stack.into, k.map_comp_assoc, w.into_pre]

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
