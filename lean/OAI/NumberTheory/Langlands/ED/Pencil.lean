module

public import OAI.NumberTheory.Langlands.ED.Division
public import OAI.NumberTheory.Langlands.AbelConcrete

/-!
# Pencil modules on the elliptic division tower

The data structures for Definitions fc:div:widths and fc:div:pencils of Paper 2.
A raw `Diagram` assigns objects to widths and arrows to maps of lines, and
`IsPencil` says it is a pencil module on a given domain. Data is totalized in order
to speak of limiting validity on growing domains without transports.

Targets are additive categories linear over K0 equipped with short exact sequences.
The extension theorem is intended for idempotent-complete exact categories; to reduce
dependencies we'll ask targets come as full subcategories of an abelian category,
closed under retracts and extensions (or closed under kernels). In particular,
this theorem isn't being used to justify such embeddings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac

universe u v

/-- Interface to a K0-linear exact category. -/
structure Target (C : Ac) where
  scalar : K0 → (X : C) → Mor X X
  short : ∀ {X Y Z : C}, Mor X Y → Mor Y Z → Prop

namespace Target

variable {C : Ac.{u}} (T : Target C)

/-- An embedding realizing the exact category. -/
structure Realization where
  cat : Ac.{u}
  [abel : Abel cat]
  j : AF C cat
  bijective : ∀ X Y, Function.Bijective (j.map (X := X) (Y := Y))
  short_iff : ∀ {X Y Z : C} (f : Mor X Y) (g : Mor Y Z),
    T.short f g ↔ ShortExactA (j.map f) (j.map g)
  retract : ∀ {X : C} {Y : cat} (i : Mor Y (j X)) (p : Mor (j X) Y),
    i ≫ₐ p = aid Y → ∃ Z, Nonempty (IsoA (j Z) Y)
  ext_or_ker :
    (∀ {X Y : C} {Z : cat} (i : Mor (j X) Z) (p : Mor Z (j Y)), ShortExactA i p →
      ∃ W, Nonempty (IsoA (j W) Z)) ∨
    (∀ {X Y : C} {Z : cat} (i : Mor Z (j X)) (f : Mor (j X) (j Y)),
      i.Monic → ExactA i f → ∃ W, Nonempty (IsoA (j W) Z))

attribute [instance] Realization.abel

/-- Valid scalar action and exact structure realized by a full embedding. -/
structure Effective : Prop where
  scalar_add : ∀ a b X, T.scalar (a+b) X = T.scalar a X + T.scalar b X
  scalar_mul : ∀ a b X, T.scalar (a*b) X = T.scalar a X ≫ₐ T.scalar b X
  scalar_one : ∀ X, T.scalar 1 X = aid X
  natural : ∀ a {X Y} (f : Mor X Y), T.scalar a X ≫ₐ f = f ≫ₐ T.scalar a Y
  realization : Nonempty T.Realization

/-- The additive functor is also K0-linear and exact. -/
structure Preserves {C' : Ac.{v}} (T' : Target C') (F : AF C C') : Prop where
  linear : ∀ a X, F.map (T.scalar a X) = T'.scalar a (F X)
  exact : ∀ ⦃X Y Z : C⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, T.short f g → T'.short (F.map f) (F.map g)

end Target

variable [Division]

/-- Data of a family. -/
structure Diagram (d : Type) [Fintype d] (C : Ac.{u}) where
  obj : Width d → C
  map : ∀ {W V}, Division.Arrow W V → Mor (obj W) (obj V)

variable {d d' : Type} [Fintype d] [Fintype d'] {C : Ac.{u}} {C' : Ac.{v}}

instance : CoeFun (Diagram d C) (fun _ => Width d → C) := ⟨Diagram.obj⟩

/-- Postcompose a family with a functor. -/
@[instance_reducible] def Diagram.post (A : Diagram d C) (F : AF C C') : Diagram d C' where
  obj W := F (A W)
  map f := F.map (A.map f)

/-- Substitute rows. -/
@[instance_reducible] def Diagram.subst (A : Diagram d C) (L : Matrix d' d GaussRat) : Diagram d' C where
  obj W := A (W.pull L)
  map f := A.map (Division.pull L f)

/-- A set of widths is a domain. -/
structure IsDomain (D : Set (Width d)) : Prop where
  nonempty : D.Nonempty
  add_diag : ∀ ⦃W⦄, W ∈ D → ∀ x : d → ℚ, (∀ i, 0 ≤ x i) → W + Width.diag x ∈ D

/-- The positive definite completion of a domain. -/
def completed (D : Set (Width d)) : Set (Width d) :=
  {V | V ∈ D ∨ ∃ W ∈ D, Width.Positive (V - W)}

/-- A pencil module: a linear functor on a domain of widths, exact on basic pencils. -/
structure IsPencil (T : Target C) (D : Set (Width d)) (A : Diagram d C) : Prop where
  domain : IsDomain D
  id : ∀ W ∈ D, A.map (Division.id W) = aid _
  comp : ∀ ⦃W V U⦄, W ∈ D → V ∈ D → U ∈ D →
    ∀ (f : Division.Arrow W V) (g : Division.Arrow V U),
    A.map (Division.comp f g) = A.map f ≫ₐ A.map g
  add : ∀ ⦃W V⦄, W ∈ D → V ∈ D → ∀ f g : Division.Arrow W V,
    A.map (f + g) = A.map f + A.map g
  scalar : ∀ W ∈ D, ∀ a : K0, A.map (a • Division.id W) = T.scalar a (A W)
  pencil : ∀ W ∈ D, ∀ i : d, T.short
    (bip.lift (A.map (Division.s W i)) (A.map (Division.t W i)))
    (bip.desc (-A.map (Division.t (W + axis i) i)) (A.map (Division.s (W + axis i) i)))

/-- Naturality on a set of widths. -/
def Diagram.Natural (A B : Diagram d C) (D : Set (Width d))
    (u : ∀ W, Mor (A W) (B W)) : Prop :=
  ∀ ⦃W V⦄, W ∈ D → V ∈ D → ∀ f : Division.Arrow W V, A.map f ≫ₐ u V = u W ≫ₐ B.map f

/-- Isomorphism on a set of widths. -/
def Diagram.IsoOn (A B : Diagram d C) (D : Set (Width d)) : Prop :=
  ∃ u v, A.Natural B D u ∧ B.Natural A D v ∧
    ∀ W ∈ D, u W ≫ₐ v W = aid _ ∧ v W ≫ₐ u W = aid _

end OAI.NumberTheory.Langlands.ED
