module

public import OAI.NumberTheory.Langlands.AG.Gr.Basic
public import Mathlib.Algebra.Module.Pi

/-!
# Linear approximations to groups

`Pilot` gives a nonempty invariant open in a representation which maps
equivariantly to the group. Use many copies of this representation for a
high-codimension approximation.
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [CommRing k] {G H : Space k} [Gr G] [Gr H]

/-- A representation of a group on an affine space. -/
structure Rep (G : Space k) [Gr G] (ι : Type) where
  act {A : CommAlgCat.{0} k} (g : G A) : (ι → A) →ₗ[A] (ι → A)
  one {A : CommAlgCat.{0} k} (x : ι → A) : act (A := A) 1 x = x
  mul {A : CommAlgCat.{0} k} (g h : G A) (x) : act (g*h) x = act g (act h x)
  map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (g : G A) (x) :
    act (G.map φ g) (φ ∘ x) = φ ∘ (act g x)

structure Pilot (G : Space k) [Gr G] where
  ι : Type
  [finite : Finite ι]
  rep : Rep G ι
  P {A : CommAlgCat.{0} k} : (ι → A) → A
  deg : ℕ
  χ {A : CommAlgCat.{0} k} : G A → A
  χ_unit {A : CommAlgCat.{0} k} (g : G A) : IsUnit (χ g)
  map_P {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (x : ι → A) :
    P (φ ∘ x) = φ (P x)
  smul_P {A : CommAlgCat.{0} k} (a : A) (x : ι → A) : P (a • x) = a ^ deg * P x
  semi {A : CommAlgCat.{0} k} (g : G A) (x) : P (rep.act g x) = χ g * P x
  base : ι → k
  good : IsUnit (P (A := CommAlgCat.of k k) base)
  gauge {A : CommAlgCat.{0} k} (x : ι → A) (h : IsUnit (P x)) : G A
  map_gauge {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (x : ι → A) (h h') :
    G.map φ (gauge x h) = gauge (φ ∘ x) h'
  equiv {A : CommAlgCat.{0} k} (g : G A) (x) (h h') :
    gauge (rep.act g x) h' = g * gauge x h

attribute [instance] Pilot.finite

/-- Group with linear chart for approximation. -/
def LinearGroup (G : Space k) [Gr G] : Prop := Nonempty (Pilot G)

/-- Vector-group kernel with section as spaces. -/
structure VectorKernel (q : G ⟶ H) (κ : Type) where
  isHom : IsHom q
  sectionMap : H ⟶ G
  split {A : CommAlgCat.{0} k} (h : H A) : q.app (sectionMap.app h) = h
  vec {A : CommAlgCat.{0} k} (v : κ → A) : G A
  map_vec {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (v : κ → A) :
    G.map φ (vec v) = vec (φ ∘ v)
  vec_add {A : CommAlgCat.{0} k} (v w : κ → A) :
    vec (v+w) = vec v * vec w
  inj (A) : Function.Injective (vec (A := A))
  q_vec {A : CommAlgCat.{0} k} (v : κ → A) : q.app (vec v) = 1
  surj {A : CommAlgCat.{0} k} (g : G A) : q.app g = 1 → ∃ v, vec v = g

end OAI.NumberTheory.Langlands.AG.Gr
