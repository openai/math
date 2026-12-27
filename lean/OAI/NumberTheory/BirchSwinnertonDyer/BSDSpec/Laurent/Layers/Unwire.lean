module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Linear.FunctorCategory


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Layers
namespace Unwire

/-- Diagram with R-action. -/
structure Net (J : Type*) [Category* J] (R : Type) [CommRing R]
    (D : Type*) [Category* D] [Abelian D] where
  diag : J ⥤ CochainComplex D ℤ
  act : R →+* End diag

variable {J : Type*} [Category* J] {R : Type} [CommRing R]
  {D : Type*} [Category* D] [Abelian D]

def QE {X Y : J ⥤ CochainComplex D ℤ} (f : X ⟶ Y) : Prop :=
  ∀ j, QuasiIso (f.app j)

def Step (X Y : Net J R D) : Prop :=
  ∃ f : X.diag ⟶ Y.diag, QE f ∧ ∀ r, X.act r ≫ f = f ≫ Y.act r

/-- Zigzag of equivariant quasi-isomorphisms. -/
abbrev Xi : Net J R D → Net J R D → Prop :=
  Relation.EqvGen Step

def unscalar (R : Type) [CommRing R] : ModuleCat.{0} R ⥤ ModuleCat.{0} ℤ where
  obj M := ModuleCat.of ℤ M
  map f := ModuleCat.ofHom (f.hom.restrictScalars ℤ)

instance : (unscalar R).Additive := ⟨rfl⟩

def pushEnd {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E]
    (F : C ⥤ E) [F.Additive] (M : C) : End M →+* End (F.obj M) where
  __ := F.mapEnd M
  map_zero' := F.map_zero _ _
  map_add' _ _ := F.map_add

abbrev Chain (J : Type*) [Category* J] (R : Type) [CommRing R] :=
  J ⥤ CochainComplex (ModuleCat.{0} R) ℤ

/-- Wire, with action by the (wired) scalar multiplications. -/
def record (W : ModuleCat.{0} ℤ ⥤ D) [W.Additive] (X : Chain J R) : Net J R D :=
  let F := (unscalar R ⋙ W).mapHomologicalComplex (ComplexShape.up ℤ)
  ⟨X ⋙ F, (pushEnd ((Functor.whiskeringRight J _ _).obj F) X).comp (algebraMap R (End X))⟩

def FinCoh (X : Chain J R) : Prop :=
  ∀ j i, Finite ((X.obj j).homology i)

def Detects (W : ModuleCat.{0} ℤ ⥤ D) : Prop :=
  ∀ M N : ModuleCat.{0} ℤ, Finite M → Finite N →
    (W.obj M ≅ W.obj N) → Nat.card M = Nat.card N

end Unwire

open Unwire

/-- If two candidates match up to equivariant quasi-isomorphism after wiring,
they are quasi-isomorphic (in fact there is a roof). -/
def Unwire : Prop :=
  ∀ {D : Type 1} [LargeCategory D] [Abelian D]
    (W : ModuleCat.{0} ℤ ⥤ D) [W.Additive]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {J : Type 1} [LargeCategory J] {R : Type} [CommRing R]
    {X Y : Chain J R},
    Detects W →
    (∀ j : J, Finite {k : J // Nonempty (k ⟶ j)}) →
    FinCoh X → FinCoh Y → Xi (record W X) (record W Y) →
    ∃ (P : Chain J R) (f : P ⟶ X) (g : P ⟶ Y), QE f ∧ QE g

end BSDSpec.Laurent.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
