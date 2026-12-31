module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Probe

/-!
The affine recognition problem and axioms Glass.
Every presentation (topos equivalent to certain display topos)
will give an affine embedding satisfying Glass.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Limits Opposite

variable {C : Type 2} [Category.{1} C]

/-- Jointly epimorphic family with Type 1 indexing set. -/
structure Roof (X : C) where
  I : Type 1
  obj : I → C
  p : ∀ i, obj i ⟶ X
  ext {Y} {f g : X ⟶ Y} : (∀ i, p i ≫ f = p i ≫ g) → f = g

def Tight (X : C) : Prop :=
  ∀ r : Roof X, ∃ s : Finset r.I, ∀ {Y} {f g : X ⟶ Y},
    (∀ i ∈ s, r.p i ≫ f = r.p i ≫ g) → f = g

/-- Point, formulated to avoid referring to terminal object. -/
def Point (X : C) : Prop := ∀ Y : C, Nonempty (Y ⟶ X)

/-- Pointed and completely projective. -/
def Button (Q : C) : Prop :=
  Point Q ∧ ∀ {X} (r : Roof X) (f : Q ⟶ X), ∃ i, ∃ g, g ≫ r.p i = f

def Orth {X Y : C} (f : X ⟶ Y) (P : C) : Prop :=
  Bijective fun g : Y ⟶ P => f ≫ g

variable [HasBinaryProducts C]

/-- Test by pointed pieces of arbitrary jointly epi families.
Only *some* such family over each P is needed. -/
def Silent {X Y : C} (f : X ⟶ Y) : Prop :=
  Tight X ∧ Tight Y ∧ ∀ P : C, ∃ r : Roof P, ∀ i,
    Point (r.obj i) → ∀ Q, Button Q → Orth (prod.map f (𝟙 (r.obj i))) Q

def Recognized (X : C) : Prop :=
  Tight X ∧ ∀ {Y Z} (f : Y ⟶ Z), Silent f → Orth f X

open scoped TensorProduct
variable {k : Type} [Field k]

namespace Box

variable {A B P T : Aff k}

abbrev prod (A P : Aff k) := op (CommAlgCat.of k (A.unop ⊗[k] P.unop))

def fst : prod A P ⟶ A := (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft).op
def snd : prod A P ⟶ P := (CommAlgCat.ofHom Algebra.TensorProduct.includeRight).op

def map (i : A ⟶ B) (j : P ⟶ T) : prod A P ⟶ prod B T :=
  (CommAlgCat.ofHom (Algebra.TensorProduct.map (coeff i) (coeff j))).op

def ok (F : Aff k ⥤ C) (A P : Aff k) : Prop :=
  IsIso (Limits.prod.lift (F.map (fst (A := A) (P := P))) (F.map snd))

end Box

/-- Affinization with product compatibility. -/
structure Envelope (F : Aff k ⥤ C) {X} {S} (a : X ⟶ F.obj S) : Prop where
  plain : ∀ Q, Orth a (F.obj Q)
  prod : ∀ P Q, Orth (prod.map a (𝟙 (F.obj P))) (F.obj Q)

/-- Abstract affine recognition hypotheses. -/
structure Glass (F : Aff k ⥤ C) : Prop where
  ff : ∀ {S T}, Bijective (F.map (X := S) (Y := T))
  prod : ∀ A P, Box.ok F A P
  tight : ∀ S, Tight (F.obj S)
  button : ∀ S, Minimal S → Retracts S → Button (F.obj S)
  peel : ∀ X, ∃ r : Roof X, ∀ i, Point (r.obj i) → F.essImage (r.obj i)

  refineRoof : ∀ P, Minimal P → ∀ r : Roof (F.obj P),
    ∃ i, Point (r.obj i) ∧ ∃ T, ∃ j : T ⟶ P, Injective (coeff j) ∧ ∃ v, v ≫ r.p i = F.map j
  envelope : ∀ X, Tight X → ∃ S, ∃ a : X ⟶ F.obj S, Envelope F a

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
