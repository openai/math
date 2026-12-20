/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

/-! # The Tate conjecture for divisors on smooth projective surfaces over finite fields -/

@[expose] public section

set_option autoImplicit false

noncomputable section

-- Use the category instance from the solution's scheme definitions.
attribute [-instance] CategoryTheory.catToReflQuiver

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace OAI.ArithmeticGeometry.FunctionField

/-! ## Projectivity and line bundles -/

section Lines

variable {X Y : Scheme.{0}}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Closed immersion in projective space (used with field base). -/
def Projective (f : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι)
    (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift f g)

/-!
We use line bundles defined by Zariski transition functions. For convenience
use one chart per point, containing that point.
-/

def germ {U : X.Opens} (s : Γ(X, U)ˣ) (x : X) (h : x ∈ U) :
    (X.presheaf.stalk x)ˣ :=
  Units.map (X.presheaf.germ U x h).hom.toMonoidHom s

structure Atlas (X : Scheme.{0}) where
  U (i : X) : X.Opens
  mem (i : X) : i ∈ U i
  /-- Frame j divided by frame i. -/
  g (i j : X) : Γ(X, U i ⊓ U j)ˣ

structure Line (X : Scheme.{0}) extends Atlas X where
  cocycle (i j k x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    germ (g i j) x ⟨hi,hj⟩ * germ (g j k) x ⟨hj,hk⟩ = germ (g i k) x ⟨hi,hk⟩

def Coboundary (a : Atlas X) : Prop :=
  ∃ u : ∀ i, Γ(X, a.U i)ˣ,
    ∀ i j x (hi : x ∈ a.U i) (hj : x ∈ a.U j),
      germ (a.g i j) x ⟨hi,hj⟩ = germ (u j) x hj / germ (u i) x hi

def restrictUnit {V U : X.Opens} (s : Γ(X, U)ˣ) (h : V ≤ U) : Γ(X, V)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom s

/-- Tensor quotient on the common cover. -/
def ratio (L M : Line X) : Atlas X where
  U i := L.U i ⊓ M.U i
  mem i := ⟨L.mem i, M.mem i⟩
  g i j := restrictUnit (L.g i j) (inf_le_inf inf_le_left inf_le_left) /
    restrictUnit (M.g i j) (inf_le_inf inf_le_right inf_le_right)

def inverseImage (f : X ⟶ Y) (L : Line Y) : Atlas X where
  U i := f ⁻¹ᵁ L.U (f i)
  mem i := L.mem (f i)
  g i j := Units.map (f.app _).hom.toMonoidHom (L.g (f i) (f j))

/-- Picard group: specify the quotient by isomorphism, group law and pullback. -/
structure Picard where
  Pic (X : Scheme.{0}) : Type
  [group : ∀ X, AddCommGroup (Pic X)]
  pull {X Y : Scheme} (f : X ⟶ Y) : Pic Y →+ Pic X
  cl {X : Scheme} (L : Line X) : Pic X
  surj {X : Scheme} : Function.Surjective (@cl X)
  iso {X : Scheme} (L M : Line X) : cl L = cl M ↔ Coboundary (ratio L M)
  sub {X : Scheme} (L M : Line X) :
    ∃ N : Line X, N.toAtlas = ratio L M ∧ cl N = cl L - cl M
  pull_cl {X Y : Scheme} (f : X ⟶ Y) (L : Line Y) :
    ∃ M : Line X, M.toAtlas = inverseImage f L ∧ pull f (cl L) = cl M

attribute [instance] Picard.group

end Lines

/-! ## Étale cohomology -/

section Et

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

-- Spell out the right adjoint used to construct the constant sheaf and its unit.
abbrev Const (X : Scheme.{0}) : AddCommGrpCat.{1} ⥤ EtSh X :=
  @constantSheaf _ _ _ _ _
    (show (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).IsRightAdjoint from inferInstance)

def generator (M : AddCommGrpCat.{1}) (U : X.Etale) :
    M ⟶ ((Const X).obj M).obj.obj (op U) :=
  (@toSheafify _ _ X.smallEtaleTopology _ _
    (show (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).IsRightAdjoint from inferInstance)
    ((Functor.const _).obj M)).app _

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

end Et

section Tate

attribute [-instance] Module.Flat.isTorsionFree IsDomain.of_isSimpleRing

open Abelian
open scoped TensorProduct

variable {X Y : Scheme.{0}}

def unitMap (f : X ⟶ Y) : Γ(Y, ⊤)ˣ →* Γ(X, ⊤)ˣ :=
  Units.map f.appTop.hom.toMonoidHom

def et (U : X.Opens) : X.Etale :=
  MorphismProperty.Over.mk _ U.ι inferInstance

def leEt {U V : X.Opens} (h : U ≤ V) : et U ⟶ et V :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h)

def etUnit {U : X.Opens} : Γ(X, U)ˣ →* Γ((et U).left, ⊤)ˣ :=
  Units.map (U.ι.appLE U ⊤ (by simp)).hom.toMonoidHom

structure Gm (X : Scheme.{0}) where
  sheaf : EtSh X
  sections (U : X.Etale) :
    sheaf.obj.obj (op U) ≃+ Additive Γ(U.left, ⊤)ˣ
  res {U V : X.Etale} (f : U ⟶ V) (s : sheaf.obj.obj (op V)) :
    (sections U (sheaf.obj.map f.op s)).toMul = unitMap f.left (sections V s).toMul

/-- An extension representing the line in H¹(G_m).
Lifts of 1 differ by the transition functions. -/
structure Extension (g : Gm X) (L : Line X) where
  E : EtSh X
  incl : g.sheaf ⟶ E
  proj : E ⟶ (Const X).obj (small ℤ)
  zero : incl ≫ proj = 0
  ses : (ShortComplex.mk incl proj zero).ShortExact
  lift (i : X) : E.obj.obj (op (et (L.U i)))
  one (i : X) : proj.hom.app _ (lift i) = generator (small ℤ) _ ⟨1⟩
  diff (i j : X) :
    E.obj.map (leEt (inf_le_right (a := L.U i))).op (lift j) -
      E.obj.map (leEt inf_le_left).op (lift i) =
    incl.hom.app _ ((g.sections _).symm (.ofMul (etUnit (L.g i j))))

/-- Adic H² with Tate twist 1, and divisor cycle class (first Chern
class) defined using Kummer short exact sequences. -/
structure Kummer (P : Picard) (ℓ : ℕ) [Fact ℓ.Prime] extends Adic ℓ 2 where
  g (X : Scheme.{0}) : Gm X
  incl (X : Scheme.{0}) (n : ℕ) : F X n ⟶ (g X).sheaf
  zero (X : Scheme.{0}) (n : ℕ) :
    incl X n ≫ (ℓ^n • 𝟙 _) = 0
  mono (X : Scheme.{0}) (n : ℕ) : Mono (incl X n)
  kernel (X : Scheme.{0}) (n : ℕ) :
    (ShortComplex.mk _ _ (zero X n)).Exact
  ses {X : Scheme} (h : IsUnit (ℓ : Γ(X, ⊤))) (n : ℕ) :
    (ShortComplex.mk _ _ (zero X n)).ShortExact
  transition (X : Scheme.{0}) (n : ℕ) :
    lower X n ≫ incl X n = ℓ • incl X (n+1)
  canonical {X Y : Scheme} (f : X ⟶ Y) (n : ℕ) (U : Y.Etale)
      (s : (F Y n).obj.obj (op U)) :
    ((g X).sections _ ((incl X n).hom.app _
        ((invImage f).onSections (coeff f n) U s))).toMul =
      unitMap (pullback.fst U.hom f)
        ((g Y).sections U ((incl Y n).hom.app _ s)).toMul

  picIso (X : Scheme.{0}) : P.Pic X ≃+ H (g X).sheaf 1
  picIso_cl {X : Scheme} (L : Line X) :
    ∃ e : Extension (g X) L, picIso X (P.cl L) = e.ses.extClass

  c1 {X : Scheme} (h : IsUnit (ℓ : Γ(X, ⊤))) : P.Pic X →+ HZ X
  c1_proj {X : Scheme} (h : IsUnit (ℓ : Γ(X, ⊤))) (x : P.Pic X) (n : ℕ) :
    proj n (c1 h x) = (picIso X x).comp (ses h n).extClass rfl

-- Geometric base change and Galois action

variable {k : Type} [Field k] (f : X ⟶ Spec (.of k)) (Ω : Type) [Field Ω] [Algebra k Ω]

abbrev bar :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))

variable {Ω}

/-- id × Spec σ -/
def galMap (σ : Gal(Ω/k)) : bar f Ω ⟶ bar f Ω :=
  pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) (𝟙 _)
    (by simp)
    (by rw [Category.comp_id, ← Spec.map_comp]
        congr 1
        ext x
        exact (σ.commutes x).symm)

/-- Geometric Frobenius: inverse q-power. -/
def geometric (k Ω : Type) [Field k] [Finite k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] :
    Gal(Ω/k) :=
  letI := Fintype.ofFinite k
  (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω).symm

variable {ℓ : ℕ} [Fact ℓ.Prime] {P : Picard}

include f in
omit [Fact ℓ.Prime] in
lemma unit (h : (ℓ : k) ≠ 0) : IsUnit (ℓ : Γ(X, ⊤)) := by
  simpa using (isUnit_iff_ne_zero.mpr h).map
    (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom)

def Kummer.c1Q (T : Kummer P ℓ) (h : IsUnit (ℓ : Γ(X, ⊤))) :
    P.Pic X →+ T.HQ X :=
  (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] _ 1).toAddMonoidHom.comp (T.c1 h)

variable (Ω)

/-- Integral cycle class map to geometric cohomology. -/
def cycleZ (T : Kummer P ℓ) (h : (ℓ : k) ≠ 0) :
    ℤ_[ℓ] ⊗[ℤ] P.Pic X →ₗ[ℤ_[ℓ]] T.HZ (bar f Ω) :=
  T.pullZ (pullback.fst _ _) ∘ₗ LinearMap.liftBaseChange ℤ_[ℓ] (T.c1 (unit f h)).toIntLinearMap

/-- Rational cycle class map to geometric cohomology. -/
def cycleQ (T : Kummer P ℓ) (h : (ℓ : k) ≠ 0) :
    ℚ_[ℓ] ⊗[ℤ] P.Pic X →ₗ[ℚ_[ℓ]] T.HQ (bar f Ω) :=
  T.pullQ (pullback.fst _ _) ∘ₗ LinearMap.liftBaseChange ℚ_[ℓ] (T.c1Q (unit f h)).toIntLinearMap

/-- Rational divisor classes span the geometric Frobenius invariants in
`H²(X̄, ℚ_ℓ(1))` in dimension at most two. -/
theorem Comparator.tate_divisors_surface :
  ∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
    Projective f → Order.krullDim X ≤ 2 →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
    Set.range (cycleQ f Ω T h) =
      {x | T.pullQ (galMap f (geometric k Ω)) x = x} := by
  sorry

/-- Integral divisor classes span the geometric Frobenius invariants in
`H²(X̄, ℤ_ℓ(1))` in dimension at most two. -/
theorem Comparator.tate_divisors_surface_integral :
  ∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
    Projective f → Order.krullDim X ≤ 2 →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
    Set.range (cycleZ f Ω T h) =
      {x | T.pullZ (galMap f (geometric k Ω)) x = x} := by
  sorry

end Tate

end OAI.ArithmeticGeometry.FunctionField
