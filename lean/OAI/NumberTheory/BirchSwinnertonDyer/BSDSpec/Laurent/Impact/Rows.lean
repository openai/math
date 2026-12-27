module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Fiber
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Čech-style sections on active axes

A preorder of stars with a face for each. At each star we have
a sections value, with a (twisted) restriction whenever one star
refines to another. We even allow "restriction" for a reflexive
arrow to be a projector; the convention implies we take sections
landing in that summand.

A face's sections mean compatible values on all its stars.
We also require this equivalent description: compatible values on
stars on all larger faces including that face. Thus we get restriction
maps along face inclusions by dropping coordinates.
The universal properties in this specification are in a *pro*
category, thus encoding formal dependence on stars.

The complex has these faces in the usual simplicial pattern,
with vertices in degree zero. We order vertices decreasingly.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Impact

abbrev Faces (J : Finset ℝ) :=
  {s : Finset ℝ // s ⊆ J ∧ s.Nonempty}

variable {J : Finset ℝ}

def vertex (s : Faces J) {n : ℕ} (h : s.val.card = n) : Fin n → ℝ :=
  Finset.orderEmbOfFin (α := ℝᵒᵈ) s.val h

/-- Omit one vertex of a positive-dimensional simplex. -/
def omitVertex (s : Faces J) {n : ℕ} (h : s.val.card = n + 2) (i : Fin (n + 2)) :
    Faces J :=
  ⟨s.val.erase (vertex s h i),
    (Finset.erase_subset _ _).trans s.prop.left,
    Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (s := s.val) (a := vertex s h i)
      omega)⟩

variable {C : Type 1} [LargeCategory C] [Abelian C]
  {A : Type} [Preorder A]

/-- Families compatible under restriction (on a locus of stars)
are uniquely induced. -/
def Represents {V : A → C}
    (res : ∀ {a b : A}, a ≤ b → (V a ⟶ V b))
    (p : A → Prop) {T : C}
    (x : ∀ a, p a → (T ⟶ V a)) : Prop :=
  ∀ {U : C} (y : ∀ a, p a → (U ⟶ V a)),
    (∀ a b (h : a ≤ b) ha hb, y a ha ≫ res h = y b hb) →
    ∃! f, ∀ a ha, f ≫ x a ha = y a ha

/-- Presentation of Cpx `X` as face sections.
The reader will see a recipe specifying the restrictions `res`
explicitly. -/
structure Rows (J : Finset ℝ) (face : A → Finset ℝ) (V : A → C)
    (X : Cpx C) where
  res {a b : A} (h : a ≤ b) : V a ⟶ V b

  obj (s : Faces J) : C
  leg (s : Faces J) (a : A) (h : s.val ⊆ face a) : obj s ⟶ V a
  coherent (s) (a b) (h : a ≤ b) (ha hb) :
    leg s a ha ≫ res h = leg s b hb
  over (s) : Represents res _ (leg s)
  here (s) : Represents res (fun a => face a = s.val) (fun a h => leg s a h.ge)

  /-- Projections onto faces. Only used at the face degree. -/
  π (i : ℤ) (s : Faces J) : X.X i ⟶ obj s
  product (i : ℤ) {U : C}
      (x : ∀ s : Faces J, (s.val.card : ℤ) - 1 = i → (U ⟶ obj s)) :
    ∃! f, ∀ s h, f ≫ π i s = x s h
  diff {n : ℕ} (s : Faces J) (h : s.val.card = n+2) (a : A) (ha) :
    X.d (n : ℤ) ((n : ℤ)+1) ≫ π _ s ≫ leg s a ha =
      ∑ i : Fin (n+2), ((-1 : ℤ)^i.val) •
        (π n (omitVertex s h i) ≫ leg _ a ((Finset.erase_subset _ _).trans ha))

def Rows.peek {face : A → Finset ℝ} {V : A → C} {X : Cpx C}
    (R : Rows J face V X) (i : ℤ)
    (s : Faces J) (a : A) (ha : s.val ⊆ face a) :
    X.X i ⟶ V a :=
  R.π i s ≫ R.leg s a ha

end BSDSpec.Laurent.Impact

end OAI.NumberTheory.BirchSwinnertonDyer
