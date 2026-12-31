module

public import OAI.NumberTheory.Langlands.ED.Pencil
public import OAI.CategoryTheory.Langlands.TensorBifunctor

/-!
# External products

A product of two pencil modules with respect to a biexact pairing has natural
identifications on split widths, called here a splitting. Its domain is the
positive definite completion of the split widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory.Langlands

universe u v w

open scoped Ac

variable {C : Ac.{u}} {C' : Ac.{v}} {F : Ac.{w}}

/-- Compatibility of a bifunctor with the linear and exact structures. -/
structure BiPreserves (T : Target C) (T' : Target C') (R : Target F)
    (P : BiAF C C' F) : Prop where
  left : ∀ X, T'.Preserves R (P.left X)
  right : ∀ Y, T.Preserves R (P.right Y)

/-- The tensor product respects the linear and exact structures. -/
def Target.PreservesTensor [SemTensor C] (T : Target C) : Prop :=
  BiPreserves T T T (tensorBi C)

variable [Division]
variable {d e : Type} [Fintype d] [Fintype e]

/-- The split domain. -/
def split (D : Set (Width d)) (E : Set (Width e)) : Set (Width (d ⊕ e)) :=
  Set.image2 Width.sum D E

/-- Completion of the split domain. -/
def joint (D : Set (Width d)) (E : Set (Width e)) : Set (Width (d ⊕ e)) :=
  completed (split D E)

/-- Natural identification on split widths. -/
structure Splitting (P : BiAF C C' F)
    (D : Set (Width d)) (E : Set (Width e)) (A : Diagram d C) (B : Diagram e C')
    (X : Diagram (d ⊕ e) F) where
  hom : ∀ (W : Width d) (V : Width e), Mor (X (W.sum V)) (P (A W) (B V))
  inv : ∀ (W : Width d) (V : Width e), Mor (P (A W) (B V)) (X (W.sum V))
  hom_inv : ∀ ⦃W V⦄, W ∈ D → V ∈ E → hom W V ≫ₐ inv W V = aid _
  inv_hom : ∀ ⦃W V⦄, W ∈ D → V ∈ E → inv W V ≫ₐ hom W V = aid _
  natural : ∀ ⦃W W' V V'⦄, W ∈ D → W' ∈ D → V ∈ E → V' ∈ E →
    ∀ (f : Division.Arrow W W') (g : Division.Arrow V V'),
      X.map (Division.box f g) ≫ₐ hom W' V' = hom W V ≫ₐ P.map (A.map f) (B.map g)

/-- A product: pencil module on the joint domain with a splitting. -/
structure IsBox (T : Target F) (P : BiAF C C' F)
    (D : Set (Width d)) (E : Set (Width e)) (A : Diagram d C) (B : Diagram e C')
    (X : Diagram (d ⊕ e) F) : Prop where
  pencil : IsPencil T (joint D E) X
  splits : Nonempty (Splitting P D E A B X)

/-- Choice of a product. -/
def box (T : Target F) (P : BiAF C C' F)
    (D : Set (Width d)) (E : Set (Width e)) (A : Diagram d C) (B : Diagram e C') :
    Diagram (d ⊕ e) F := by
  classical
  exact if h : ∃ X, IsBox T P D E A B X then h.choose else ⟨fun _ => 0, fun _ => 0⟩

/-- Product of all-width families with respect to the tensor. -/
@[instance_reducible] def cross [SemTensor C] (T : Target C) (A : Diagram d C) (B : Diagram e C) :
    Diagram (d ⊕ e) C :=
  box T (tensorBi C) Set.univ Set.univ A B

end OAI.NumberTheory.Langlands.ED
