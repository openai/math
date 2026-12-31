module

public import OAI.NumberTheory.Langlands.AG.Fluid.Basic

/-! # Cartesian diagrams -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Fluid

open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X F : Fluid k} {A B C D : CommAlgCat.{0} k}
  {x : X.obj A} {y : X.obj B} {z : X.obj C}

class Free (X : Fluid k) : Prop extends Moves X where
  all_cart {A B : _} {x : X.obj A} {y : X.obj B} (f : X.hom x y) : Cart f

export Free (all_cart)

/-- Full subdomain -/
structure Region (X : Fluid k) where
  has {A : _} : X.obj A → Prop

variable {s t : Region X}

instance : Preorder (Region X) where
  le r s := ∀ ⦃A⦄ ⦃x : X.obj A⦄, r.has x → s.has x
  le_refl _ _ _ := fun h => h
  le_trans _ _ _ a b _ _ h := b (a h)

instance : OrderTop (Region X) where
  top := ⟨fun _ => True⟩
  le_top _ _ _ _ := trivial

def Region.Up (s : Region X) :=
  ∀ ⦃A B⦄ ⦃x : X.obj A⦄ ⦃y : X.obj B⦄, X.hom x y → s.has x → s.has y

def Region.Local (s : Region X) :=
  ∀ ⦃A⦄ (x : X.obj A), FLocal A fun φ =>
    ∃ y, ∃ a : X.hom x y, ⌊a⌋ₐ = φ ∧ s.has y

structure Diagram (s : Region X) (F : Fluid k) where
  obj {A : _} {x : X.obj A} (h : s.has x) : F.obj A
  arr {A B : _} {x : X.obj A} {y : X.obj B}
    (a : X.hom x y) (h : s.has x) (i : s.has y) : F.hom (obj h) (obj i)
  base {A B : _} {x : X.obj A} {y : X.obj B}
    (a : X.hom x y) (h i) : ⌊arr a h i⌋ₐ = ⌊a⌋ₐ
  comp {A B C : _} {x : X.obj A} {y : X.obj B} {z : X.obj C}
    (a : X.hom x y) (b : X.hom y z) (h i j) :
    arr (a ≫ₐ b) h j = arr a h i ≫ₐ arr b i j

namespace Diagram

attribute [simp] base

def pull (M : Diagram t F) (e : s ≤ t) : Diagram s F where
  obj h := M.obj (e h)
  arr a h i := M.arr a (e h) (e i)
  base _ _ _ := M.base ..
  comp _ _ _ _ _ := M.comp ..

structure Nat (M N : Diagram s F) where
  app {A : _} {x : X.obj A} (h : s.has x) : F.hom (M.obj h) (N.obj h)
  base {A : _} {x : X.obj A} (h : s.has x) : ⌊app h⌋ₐ = 𝟙 A
  nat {A B : _} {x : X.obj A} {y : X.obj B} (a : X.hom x y) (h i) :
    M.arr a h i ≫ₐ app i = app h ≫ₐ N.arr a h i

attribute [simp] Nat.base

def Good (P : Pool F) (M : Diagram s F) :=
  ∀ ⦃A⦄ ⦃x : X.obj A⦄ (h : s.has x), P.ok (M.obj h)

def Strong (M : Diagram s F) :=
  ∀ ⦃A B⦄ ⦃x : X.obj A⦄ ⦃y : X.obj B⦄
    (a : X.hom x y) (h i), Cart (M.arr a h i)

def AlongFlat (M : Diagram s F) :=
  ∀ ⦃A B⦄ ⦃x : X.obj A⦄ ⦃y : X.obj B⦄
    (a : X.hom x y) (h i), FF ⌊a⌋ₐ → Cart (M.arr a h i)

namespace Nat

variable {M N L : Diagram t F}

def pull (f : M.Nat N) (e : s ≤ t) : (M.pull e).Nat (N.pull e) where
  app h := f.app (e h)
  base _ := f.base _
  nat _ _ _ := f.nat ..

def trans (f : M.Nat N) (g : N.Nat L) : M.Nat L where
  app h := f.app h ≫ₐ g.app h
  base _ := by simp
  nat _ _ _ := by rw [← assoc,f.nat,assoc,g.nat,assoc]

def Iso (f : M.Nat N) :=
  ∀ ⦃A⦄ ⦃x : X.obj A⦄ (h : t.has x), Cart (f.app h)

@[ext] lemma ext {f g : M.Nat N}
    (h : ∀ ⦃A⦄ ⦃x : X.obj A⦄ (i : t.has x), f.app i = g.app i) : f = g := by
  cases f; cases g; congr
  funext A x i
  exact h i

end Nat

end Diagram
open Diagram

/-- Extension along a dense region -/
structure Extend (P : Pool F) (e : s ≤ t) : Prop where
  object {M : Diagram s F} : M.Good P → M.Strong →
    ∃ N : Diagram t F, N.Good P ∧ N.Strong ∧ ∃ f : M.Nat (N.pull e), f.Iso
  hom {M N : Diagram t F} : M.Good P → M.Strong → N.AlongFlat →
    Function.Bijective fun f : M.Nat N => f.pull e

lemma Extend.trans {P : Pool F} {r : Region X} {d : r ≤ s} {e : s ≤ t}
    (u : Extend P d) (v : Extend P e) : Extend P (le_trans d e) where
  object h k := by
    obtain ⟨M,i,j,f,p⟩ := u.object h k
    obtain ⟨N,i',j',g,q⟩ := v.object i j
    exact ⟨N,i',j',f.trans (g.pull d),fun _ _ _ => (p _).comp (q _)⟩
  hom {M N} h k a := by
    have b := u.hom (M:=M.pull e) (N:=N.pull e) (fun _ _ _ => h _)
      (fun _ _ _ _ _ _ _ => k _ _ _) (fun _ _ _ _ _ _ _ => a _ _ _)
    exact b.comp (v.hom h k a)

/- Canonical movements of points -/

section
variable [Free X]

def shift (x : X.obj A) (φ : A ⟶ B) : X.obj B := (move x φ).choose
def via (x : X.obj A) (φ : A ⟶ B) : X.hom x (shift x φ) :=
  (move x φ).choose_spec.choose

@[simp] lemma base_via (x : X.obj A) (φ : A ⟶ B) :
    ⌊via x φ⌋ₐ = φ := (move x φ).choose_spec.choose_spec.1

lemma Region.Local.shift (h : s.Local) (u : s.Up) (x : X.obj A) :
    FLocal A (fun φ => s.has (shift x φ)) := by
  refine (h x).mono ?_
  rintro B φ ⟨y,a,rfl,i⟩
  exact u ((all_cart a).lift (𝟙 B) (via x ⌊a⌋ₐ) (by simp)).choose i

end
end OAI.NumberTheory.Langlands.AG.Fluid
