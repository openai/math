module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.NumberTheory.Padics.RingHoms


@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
namespace OAI.ArithmeticGeometry.FunctionField

open Abelian

abbrev EtSh (X : Scheme.{0}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{1}

scoped instance (X : Scheme.{0}) : HasExt.{1} (EtSh X) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  have : IsGrothendieckAbelian.{1} (EtSh X) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  infer_instance

variable {X Y : Scheme.{0}}

abbrev H (F : EtSh X) (i : ℕ) : Type 1 := Sheaf.H F i

def baseChange (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  letI : MorphismProperty.HasPullbacksAlong (@Etale.{0}) f := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale.{0}) f :=
    ⟨fun sq h => MorphismProperty.IsStableUnderBaseChange.of_isPullback sq h⟩
  MorphismProperty.Over.pullback (@Etale.{0}) ⊤ f

abbrev small (R : Type) [AddCommGroup R] : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ULift R)

section

-- Use the right adjoint from HasSheafify, as in the Mathlib-only statements.
attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint

abbrev Const (X : Scheme.{0}) : AddCommGrpCat.{1} ⥤ EtSh X :=
  @constantSheaf _ _ _ _ _
    (show (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).IsRightAdjoint from inferInstance)

def generator (M : AddCommGrpCat.{1}) (U : X.Etale) :
    M ⟶ ((Const X).obj M).obj.obj (op U) :=
  (@toSheafify _ _ X.smallEtaleTopology _ _
    (show (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).IsRightAdjoint from inferInstance)
    ((Functor.const _).obj M)).app _

end

/-- Exact inverse image adjoint to pushforward, and canonical pull on constants. -/
structure InverseImage (f : X ⟶ Y) where
  [continuous : (baseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology]
  star : EtSh Y ⥤ EtSh X
  adj : star ⊣ (baseChange f).sheafPushforwardContinuous AddCommGrpCat.{1}
    Y.smallEtaleTopology X.smallEtaleTopology
  [add : star.Additive]
  [lex : PreservesFiniteLimits star]
  [rex : PreservesFiniteColimits star]
  constant (M : AddCommGrpCat.{1}) : star.obj ((Const Y).obj M) ≅ (Const X).obj M
  canonical (M : AddCommGrpCat.{1}) (U : Y.Etale) :
    generator M U ≫ (adj.homEquiv _ _ (constant M).hom).hom.app (op U)
      = generator M ((baseChange f).obj U)

attribute [instance] InverseImage.add InverseImage.lex InverseImage.rex

variable {f : X ⟶ Y}

abbrev InverseImage.onSections (p : InverseImage f) {A : EtSh Y} {B : EtSh X}
    (a : p.star.obj A ⟶ B) (U : Y.Etale) :
    A.obj.obj (op U) ⟶ B.obj.obj (op ((baseChange f).obj U)) :=
  (p.adj.homEquiv _ _ a).hom.app (op U)

/-- Pullback on sheaf cohomology for a map of coefficients. -/
def InverseImage.pull (p : InverseImage f) {A : EtSh Y} {B : EtSh X}
    (a : p.star.obj A ⟶ B) (i : ℕ) (x : H A i) : H B i :=
  (Ext.mk₀ (p.constant (small ℤ)).inv).comp
    ((x.mapExactFunctor p.star).comp (Ext.mk₀ a) (add_zero i)) (zero_add i)

open scoped TensorProduct

set_option maxHeartbeats 1000000 in
/-- Ordinary inverse-limit convention at ℓ.

`F X n` will be the level ℓⁿ sheaf, either constant or roots of unity.
-/
structure Adic (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) where
  F (X : Scheme.{0}) (n : ℕ) : EtSh X
  lower (X : Scheme.{0}) (n : ℕ) : F X (n+1) ⟶ F X n
  invImage {X Y : Scheme} (f : X ⟶ Y) : InverseImage f
  coeff {X Y : Scheme} (f : X ⟶ Y) (n : ℕ) :
    (invImage f).star.obj (F Y n) ⟶ F X n

  /-- Integral adic cohomology. -/
  HZ (X : Scheme.{0}) : Type 1
  [group : ∀ X, AddCommGroup (HZ X)]
  [scalars : ∀ X, Module ℤ_[ℓ] (HZ X)]
  proj {X : Scheme} (n : ℕ) : HZ X →+ H (F X n) i
  smul {X : Scheme} (a : ℤ_[ℓ]) (n : ℕ) (x : HZ X) :
    proj n (a • x) = (a.toZModPow n).val • proj n x
  compat {X : Scheme} (x : HZ X) (n : ℕ) :
    Sheaf.H.map (lower X n) i (proj (n+1) x) = proj n x
  limit {X : Scheme} (y : ∀ n, H (F X n) i) :
    (∀ n, Sheaf.H.map (lower X n) i (y (n+1)) = y n) →
    ∃! x : HZ X, ∀ n, proj n x = y n

  pullZ {X Y : Scheme} (f : X ⟶ Y) : HZ Y →ₗ[ℤ_[ℓ]] HZ X
  pullZ_proj {X Y : Scheme} (f : X ⟶ Y) (x : HZ Y) (n : ℕ) :
    proj n (pullZ f x) = (invImage f).pull (coeff f n) i (proj n x)

attribute [instance] Adic.group Adic.scalars

variable {ℓ : ℕ} [Fact ℓ.Prime] {i : ℕ} (h : Adic ℓ i)

/-- Rational adic cohomology. -/
abbrev Adic.HQ (X : Scheme.{0}) := ℚ_[ℓ] ⊗[ℤ_[ℓ]] h.HZ X

def Adic.pullQ (f : X ⟶ Y) : h.HQ Y →ₗ[ℚ_[ℓ]] h.HQ X :=
  (h.pullZ f).baseChange ℚ_[ℓ]

end OAI.ArithmeticGeometry.FunctionField
