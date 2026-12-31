module

public import OAI.NumberTheory.Langlands.Fpqc

/-!
# Mapping and gluing scalar-varying data

A small implementation sufficient for modules and weak-perfect complexes.
We keep explicit the grading of a morphism by a ring map, as a projection
rather than an index.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

universe u

structure Fluid (k : Type) [CommRing k] where
  obj : CommAlgCat.{0} k → Type u
  hom {A B} : obj A → obj B → Type
  id {A} (x : obj A) : hom x x
  comp {A B C} {x : obj A} {y : obj B} {z : obj C} : hom x y → hom y z → hom x z
  id_comp {A B} {x : obj A} {y : obj B} (f : hom x y) : comp (id x) f = f
  comp_id {A B} {x : obj A} {y : obj B} (f : hom x y) : comp f (id y) = f
  assoc {A B C D} {x : obj A} {y : obj B} {z : obj C} {w : obj D}
    (f : hom x y) (g : hom y z) (h : hom z w) :
    comp (comp f g) h = comp f (comp g h)
  base {A B} {x : obj A} {y : obj B} : hom x y → (A ⟶ B)
  base_id {A} (x : obj A) : base (id x) = 𝟙 A
  base_comp {A B C} {x : obj A} {y : obj B} {z : obj C} (f : hom x y) (g : hom y z) :
    base (comp f g) = base f ≫ base g

namespace Fluid

attribute [simp] id_comp comp_id assoc base_id base_comp

scoped infixr:80 " ≫ₐ " => Fluid.comp _
scoped notation "⌊" f "⌋ₐ" => Fluid.base _ f

variable {k : Type} [CommRing k] {F : Fluid k} {A B C D : CommAlgCat.{0} k}
  {x : F.obj A} {y : F.obj B} {z : F.obj C} {w : F.obj D}

structure Cart (f : F.hom x y) : Prop where
  lift {C : _} {z : F.obj C} (ψ : B ⟶ C) (h : F.hom x z)
    (e : ⌊f⌋ₐ ≫ ψ = ⌊h⌋ₐ) :
    ∃ g, ⌊g⌋ₐ = ψ ∧ f ≫ₐ g = h
  ext {C : _} {z : F.obj C} {g g' : F.hom y z} :
    ⌊g⌋ₐ = ⌊g'⌋ₐ → f ≫ₐ g = f ≫ₐ g' → g = g'

lemma cart_id (x : F.obj A) : Cart (F.id x) where
  lift ψ h e := ⟨h, by simpa using e.symm, by simp⟩
  ext _ h := by simpa using h

variable {f : F.hom x y} {g : F.hom y z}

lemma Cart.comp (h : Cart f) (i : Cart g) : Cart (f ≫ₐ g) where
  lift ψ a e := by
    obtain ⟨b,s,rfl⟩ := h.lift (⌊g⌋ₐ ≫ ψ) a (by simpa using e)
    obtain ⟨c,t,rfl⟩ := i.lift ψ b s.symm
    exact ⟨c,t,by simp⟩
  ext e d := i.ext e (h.ext (by simp [e]) (by simpa using d))

lemma Cart.of_comp (h : Cart f) (i : Cart (f ≫ₐ g)) : Cart g where
  lift ψ a e := by
    obtain ⟨b,s,d⟩ := i.lift ψ (f ≫ₐ a) (by simp [e])
    exact ⟨b,s,h.ext (by simp [s,e]) (by simpa using d)⟩
  ext e d := i.ext e (by simp [d])

class Moves (F : Fluid k) : Prop where
  move {A B : _} (x : F.obj A) (φ : A ⟶ B) :
    ∃ y f, ⌊f⌋ₐ = φ ∧ Cart (f : F.hom x y)

export Moves (move)

abbrev FF (f : A ⟶ B) := f.hom.toRingHom.Flat

/-- Data after arbitrary scalar moves satisfying a cosieve predicate. -/
structure Flood (F : Fluid k) (A : CommAlgCat.{0} k) where
  dom {B : _} : (A ⟶ B) → Prop
  obj {B : _} (φ : A ⟶ B) : dom φ → F.obj B
  map {B C : _} {φ : A ⟶ B} {ω : A ⟶ C}
    (ψ : B ⟶ C) (e : φ ≫ ψ = ω) (h : dom φ) (i : dom ω) :
    F.hom (obj φ h) (obj ω i)
  base {B C : _} {φ : A ⟶ B} {ω : A ⟶ C} (ψ : B ⟶ C)
    (e : φ ≫ ψ = ω) (h : dom φ) (i : dom ω) : ⌊map ψ e h i⌋ₐ = ψ
  comp {B C D : _} {φ : A ⟶ B} {ω : A ⟶ C} {η : A ⟶ D}
    (ψ : B ⟶ C) (ζ : C ⟶ D) (e : φ ≫ ψ = ω) (r : ω ≫ ζ = η)
    (h : dom φ) (i : dom ω) (j : dom η) :
    map ψ e h i ≫ₐ map ζ r i j =
      map (ψ ≫ ζ) (by rw [←Category.assoc,e,r]) h j

structure Flood.Source (p : Flood F A) (x : F.obj A) where
  leg {B : _} (φ : A ⟶ B) (h : p.dom φ) : F.hom x (p.obj φ h)
  base {B : _} (φ : A ⟶ B) (h) : ⌊leg φ h⌋ₐ = φ
  cart {B : _} (φ : A ⟶ B) (h) : Cart (leg φ h)
  nat {B C : _} {φ : A ⟶ B} {ω : A ⟶ C} (ψ : B ⟶ C) (e : φ ≫ ψ = ω)
    (h : p.dom φ) (i : p.dom ω) :
    leg φ h ≫ₐ p.map ψ e h i = leg ω i

attribute [simp] Flood.base Flood.Source.base

/-- Stack axioms for a "nice" class in a fluid. -/
structure Pool (F : Fluid k) where
  ok {A : _} : F.obj A → Prop
  lift {A B : _} {x : F.obj A} (h : ok x) (φ : A ⟶ B) :
    ∃ y f, ⌊f⌋ₐ = φ ∧ Cart (f : F.hom x y) ∧ ok y
  descent {A : _} (p : Flood F A)
    (cover : FLocal A p.dom)
    (cosieve : ∀ {B C} {φ : A ⟶ B}, p.dom φ → ∀ ψ : B ⟶ C, p.dom (φ ≫ ψ))
    (good : ∀ {B} (φ : A ⟶ B) (h), ok (p.obj φ h))
    (cart : ∀ {B C} {φ : A ⟶ B} {ω : A ⟶ C} (ψ : B ⟶ C) (e : φ ≫ ψ = ω)
      h i, Cart (p.map ψ e h i)) :
    ∃ x, ok x ∧ Nonempty (p.Source x)
  detect {A B : _} {x : F.obj A} {y : F.obj B} {f g : F.hom x y}
    (h : ok x) (e : ⌊f⌋ₐ = ⌊g⌋ₐ)
    (agree : FLocal B (fun ψ => FF ψ →
      ∃ z, ∃ (b : F.hom y z), ⌊b⌋ₐ = ψ ∧ Cart b ∧ f ≫ₐ b = g ≫ₐ b)) :
    f = g
  glue {A B : _} {x : F.obj A} {y : F.obj B}
    (h : ok x) (φ : A ⟶ B) (c : FlatCover B)
    {z : ∀ i, F.obj (c.B i)} (b : ∀ i, F.hom y (z i)) (a : ∀ i, F.hom x (z i))
    (bb : ∀ i, ⌊b i⌋ₐ = c.f i) (ba : ∀ i, ⌊a i⌋ₐ = φ ≫ c.f i)
    (cart : ∀ i, Cart (b i))
    (match' : ∀ {D} {w : F.obj D} (i j)
      (d : F.hom (z i) w) (e : F.hom (z j) w),
      Cart d → Cart e → FF ⌊d⌋ₐ → FF ⌊e⌋ₐ → b i ≫ₐ d = b j ≫ₐ e →
        a i ≫ₐ d = a j ≫ₐ e) :
    ∃ f, ⌊f⌋ₐ = φ ∧ ∀ i, f ≫ₐ b i = a i
  clear {A B : _} {x : F.obj A} {y : F.obj B}
    (h : ok x) (i : ok y) {f : F.hom x y} :
    FLocal B (fun ψ => FF ψ →
      ∃ z, ∃ (b : F.hom y z), ⌊b⌋ₐ = ψ ∧ Cart b ∧ Cart (f ≫ₐ b)) →
    Cart f

end Fluid
end OAI.NumberTheory.Langlands.AG
