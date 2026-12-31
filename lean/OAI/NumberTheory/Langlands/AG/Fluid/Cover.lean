module

public import OAI.NumberTheory.Langlands.AG.Fluid.Diagram

/-!
# Two-level descent data

A presentation uses a locally covering family of tokens (vertices), and edges
which locally represent all overlaps. Compatibility is tested on triangles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Fluid

universe u

variable {k : Type} [CommRing k] {X F : Fluid k}

structure Cover (X : Fluid k) where
  I : Type u
  R : I → CommAlgCat.{0} k
  x : ∀ i, X.obj (R i)
  E : I → I → Type u
  S {i j : I} : E i j → CommAlgCat.{0} k
  w {i j : I} : ∀ e : E i j, X.obj (S e)
  l {i j : I} : ∀ e : E i j, X.hom (x i) (w e)
  r {i j : I} : ∀ e : E i j, X.hom (x j) (w e)

namespace Cover

variable {A B C : CommAlgCat.{0} k}

def region (H : Cover X) : Region X where
  has y := ∃ i, Nonempty (X.hom (H.x i) y)

lemma region_up (H : Cover X) : H.region.Up := by
  rintro _ _ _ _ f ⟨i,⟨a⟩⟩
  exact ⟨i,⟨a ≫ₐ f⟩⟩

variable {H : Cover X} {i j m : H.I}

structure Span {y : X.obj A} (a : X.hom (H.x i) y) (b : X.hom (H.x j) y) where
  e : H.E i j
  f : X.hom (H.w e) y
  left : H.l e ≫ₐ f = a
  right : H.r e ≫ₐ f = b

variable {y : X.obj A} {z : X.obj B} {a : X.hom (H.x i) y} {b : X.hom (H.x j) y}

def Span.postTo (s : Span a b) (f : X.hom y z)
    {a' : X.hom (H.x i) z} {b' : X.hom (H.x j) z}
    (e : a ≫ₐ f = a') (d : b ≫ₐ f = b') :
    Span a' b' where
  e := s.e
  f := s.f ≫ₐ f
  left := by rw [← assoc, s.left, e]
  right := by rw [← assoc, s.right, d]

abbrev Span.post (s : Span a b) (f : X.hom y z) :=
  s.postTo f rfl rfl

structure Valid (H : Cover X) : Prop where
  seed : H.region.Local
  cover {i j : H.I} {A : _} {y : X.obj A} (a : X.hom (H.x i) y) (b : X.hom (H.x j) y) :
    FLocal A fun {B} φ => ∀ {z : X.obj B} (f : X.hom y z), ⌊f⌋ₐ = φ →
      Nonempty (Span (a ≫ₐ f) (b ≫ₐ f))

structure Data (H : Cover X) (F : Fluid k) where
  x : ∀ i, F.obj (H.R i)
  w {i j : H.I} : ∀ e : H.E i j, F.obj (H.S e)
  l {i j : H.I} : ∀ e : H.E i j, F.hom (x i) (w e)
  r {i j : H.I} : ∀ e : H.E i j, F.hom (x j) (w e)
  left {i j : H.I} (e : H.E i j) : ⌊l e⌋ₐ = ⌊H.l e⌋ₐ
  right {i j : H.I} (e : H.E i j) : ⌊r e⌋ₐ = ⌊H.r e⌋ₐ

namespace Data

attribute [simp] left right

structure Hom (M N : H.Data F) where
  v : ∀ i, F.hom (M.x i) (N.x i)
  e {i j : H.I} : ∀ a : H.E i j, F.hom (M.w a) (N.w a)
  base (i : H.I) : ⌊v i⌋ₐ = 𝟙 _
  base_edge {i j : H.I} (a : H.E i j) : ⌊e a⌋ₐ = 𝟙 _
  left {i j : H.I} (a : H.E i j) : M.l a ≫ₐ e a = v i ≫ₐ N.l a
  right {i j : H.I} (a : H.E i j) : M.r a ≫ₐ e a = v j ≫ₐ N.r a

variable {M N L : H.Data F}

attribute [simp] Hom.base Hom.base_edge

def Hom.then (f : Hom M N) (g : Hom N L) : Hom M L where
  v i := f.v i ≫ₐ g.v i
  e a := f.e a ≫ₐ g.e a
  base _ := by simp
  base_edge _ := by simp
  left _ := by rw [← assoc, f.left, assoc, g.left, assoc]
  right _ := by rw [← assoc, f.right, assoc, g.right, assoc]

/-- Admissible descent data: cartesian and consistent on triangles. -/
structure Valid (P : Pool F) (M : H.Data F) : Prop where
  good (i : H.I) : P.ok (M.x i)
  left {i j : H.I} (e : H.E i j) : Cart (M.l e)
  right {i j : H.I} (e : H.E i j) : Cart (M.r e)
  fill {i j m : H.I} (e : H.E i j) (d : H.E j m) (t : H.E i m)
    {A : _} {y : X.obj A}
    (b : X.hom (H.w e) y) (c : X.hom (H.w d) y) (a : X.hom (H.w t) y)
    (h₁ : H.l e ≫ₐ b = H.l t ≫ₐ a)
    (h₂ : H.r e ≫ₐ b = H.l d ≫ₐ c)
    (h₃ : H.r d ≫ₐ c = H.r t ≫ₐ a) :
    FLocal A fun {B} φ =>
      ∃ (z : F.obj B) (u : F.hom (M.w e) z) (v : F.hom (M.w d) z) (w : F.hom (M.w t) z),
        ⌊u⌋ₐ = ⌊b⌋ₐ ≫ φ ∧ ⌊v⌋ₐ = ⌊c⌋ₐ ≫ φ ∧ ⌊w⌋ₐ = ⌊a⌋ₐ ≫ φ ∧
        Cart u ∧ M.l e ≫ₐ u = M.l t ≫ₐ w ∧ M.r e ≫ₐ u = M.l d ≫ₐ v ∧
          M.r d ≫ₐ v = M.r t ≫ₐ w

end Data

abbrev Diag (X F : Fluid k) := Diagram (⊤ : Region X) F

lemma region_x (H : Cover X) (i) : H.region.has (H.x i) := ⟨i,⟨X.id _⟩⟩

lemma region_w {i j : H.I} (e : H.E i j) : H.region.has (H.w e) := ⟨i,⟨H.l e⟩⟩

def part (H : Cover X) (M : Diagram H.region F) : H.Data F where
  x i := M.obj (H.region_x i)
  w e := M.obj (region_w e)
  l e := M.arr (H.l e) _ _
  r e := M.arr (H.r e) _ _
  left _ := M.base ..
  right _ := M.base ..

def mark {M N : Diagram H.region F} (f : M.Nat N) : (H.part M).Hom (H.part N) where
  v _ := f.app _
  e _ := f.app _
  base _ := f.base _
  base_edge _ := f.base _
  left _ := f.nat ..
  right _ := f.nat ..

/-- Read off data on the cover. -/
def data (H : Cover X) (M : Diag X F) : H.Data F where
  x i := M.obj (x := H.x i) trivial
  w e := M.obj (x := H.w e) trivial
  l e := M.arr (H.l e) trivial trivial
  r e := M.arr (H.r e) trivial trivial
  left _ := M.base ..
  right _ := M.base ..

end Cover
end Fluid
end OAI.NumberTheory.Langlands.AG
