/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

/-! # Birch and Swinnerton-Dyer over global function fields -/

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

/-! ## The base curve and its completions -/

section BaseCurve

structure Curve where
  k : Type
  [field : Field k]
  [finite : Finite k]
  X : Scheme.{0}
  π : X ⟶ Spec (.of k)
  smooth : Smooth π
  projective : Projective π
  connected : GeometricallyConnected π
  dim : Order.krullDim X = 1

attribute [instance] Curve.field Curve.finite

namespace Curve

variable (B : Curve)

def q := Nat.card B.k

structure Place where
  x : B.X
  closed : IsClosed ({x} : Set B.X)

variable {B}

def Place.q (v : B.Place) := Nat.card (B.X.residueField v.x)

abbrev Place.stalk (v : B.Place) := B.X.presheaf.stalk v.x

variable (B)

/-- Properties of the base curve. -/
class Good : Prop where
  integral : IsIntegral B.X
  noetherian : IsLocallyNoetherian B.X
  codim (v : B.Place) : Order.coheight v.x = 1
  finite (v : B.Place) : Finite (B.X.residueField v.x)

attribute [instance] Good.integral Good.noetherian

section
variable {B} [B.Good]

/-- Order at v of the given rational section (a times the generic frame). -/
def orderAt (L : Line B.X) (a : B.X.functionFieldˣ) (v : B.Place) : ℤ :=
  let η := genericPoint B.X
  have h : η ∈ L.U v.x :=
    ((genericPoint_spec B.X).specializes (show v.x ∈ Set.univ from trivial)).mem_open
      (L.U v.x).isOpen (L.mem _)
  B.X.ord ((a : B.X.functionField) * (germ (L.g v.x η) η ⟨h, L.mem _⟩).val) v.x

variable (B)

structure Degrees (P : Picard) where
  degree : P.Pic B.X → ℝ
  support (L : Line B.X) (a : B.X.functionFieldˣ) : {v : B.Place | orderAt L a v ≠ 0}.Finite
  log_normalization (L : Line B.X) (a : B.X.functionFieldˣ) :
    degree (P.cl L) = ∑ᶠ v : B.Place, Real.log v.q * (orderAt L a v : ℝ)

end

/-- The function field and its maps from the local rings. -/
class Generic extends Good B where
  K : Type
  [fieldK : Field K]
  η : Spec (.of K) ⟶ B.X
  incl (v : B.Place) : v.stalk →+* K

attribute [implicit_reducible, instance] Generic.fieldK

export Generic (K η)

/-- The function field and structure maps. -/
abbrev canonical [Good B] : Generic B where
  K := B.X.functionField
  η := B.X.fromSpecStalk (genericPoint B.X)
  incl _ := algebraMap _ _

variable [Generic B]

open IsLocalRing

/-- Completions: fraction fields of adic completions. -/
class Completions where
  Ohat (v : B.Place) : Type
  [ring (v : B.Place) : CommRing (Ohat v)]
  domain (v : B.Place) : IsDomain (Ohat v)
  completeIso (v : B.Place) :
    AdicCompletion (maximalIdeal v.stalk) v.stalk ≃+* Ohat v
  Kv (v : B.Place) : Type
  [field (v : B.Place) : Field (Kv v)]
  [algebra (v : B.Place) : Algebra (Ohat v) (Kv v)]
  fraction (v : B.Place) : IsFractionRing (Ohat v) (Kv v)
  localization (v : B.Place) : B.K →+* Kv v
  compatible (v : B.Place) (a : v.stalk) :
    localization v (Generic.incl v a) =
      algebraMap (Ohat v) (Kv v) (completeIso v (algebraMap _ _ a))

attribute [implicit_reducible, instance] Completions.ring Completions.field Completions.algebra

namespace Place

export Completions (Ohat localization)

variable {B} [B.Completions]

abbrev K (v : B.Place) := Completions.Kv v

end Place
end Curve

end BaseCurve

/-! ## Dual abelian varieties, Néron–Tate heights and regulators -/

section Heights

open MonoidalCategory CartesianMonoidalCategory MonObj Filter
open scoped Topology

/-- Abelian varieties: proper geometrically integral group varieties. -/
structure AV (K : Type) [Field K] where
  obj : Over (Spec (.of K))
  [group : GrpObj obj]
  [proper : IsProper obj.hom]
  [geom : GeometricallyIntegral obj.hom]

attribute [instance] AV.group AV.proper AV.geom

section Dual

variable {K : Type} [Field K] (P : Picard)
  (A D : AV K) {S T : Over (Spec (.of K))}

instance : IsCommMonObj A.obj :=
  isCommMonObj_of_isProper_of_geometricallyIntegral _

/-- Rational points. -/
abbrev AV.points := Additive (𝟙_ _ ⟶ A.obj)

/-- Algebraic triviality, used over algebraically closed fields. -/
def AlgTrivial (X : Over (Spec (.of K))) (L : P.Pic X.left) : Prop :=
  ∃ (T : Over (Spec (.of K))) (_ : IsSeparated T.hom)
    (_ : LocallyOfFiniteType T.hom) (_ : QuasiCompact T.hom)
    (_ : ConnectedSpace T.left)
    (F : P.Pic (X ⊗ T).left) (s t : 𝟙_ _ ⟶ T),
    P.pull (lift (𝟙 _) (toUnit X ≫ s)).left F = L ∧
    P.pull (lift (𝟙 _) (toUnit X ≫ t)).left F = 0

def reindex (f : S ⟶ T) :=
  P.pull (A.obj ◁ f).left

/-- A family of line classes on A, trivial along the zero section
and algebraically trivial on every geometric fibre. -/
def Family0 (L : P.Pic (A.obj ⊗ T).left) : Prop :=
  P.pull (lift (toUnit T ≫ η[A.obj]) (𝟙 T)).left L = 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : Spec (.of Ω) ⟶ Spec (.of K))
      (t : Over.mk i ⟶ T),
    AlgTrivial P (Over.mk (pullback.snd A.obj.hom i)) (reindex P A t L)

/-- D is the dual abelian variety, with Poincaré bundle L:
it represents the families above (addition corresponds to tensoring). -/
def Dual (L : P.Pic (A.obj ⊗ D.obj).left) : Prop :=
  Family0 P A L ∧
  (∀ (T : Over (Spec (.of K))) (F : P.Pic (A.obj ⊗ T).left),
    Family0 P A F → ∃! f : T ⟶ D.obj, reindex P A f L = F) ∧
  reindex P A μ[D.obj] L =
    reindex P A (fst _ _) L + reindex P A (snd _ _) L

end Dual

section Height

variable {B : Curve} [B.Generic]
  {P : Picard}
  (d : B.Degrees P)

/-- Proper model equipped with an extension of the line bundle. We allow
non-flat models. -/
structure Model (Y : Over (Spec (.of B.K))) (L : P.Pic Y.left) where
  obj : Over B.X
  proper : IsProper obj.hom
  inclusion : Y.left ⟶ obj.left
  generic : IsPullback inclusion Y.hom obj.hom B.η
  line : P.Pic obj.left
  extension : P.pull inclusion line = L

variable {Y : Over (Spec (.of B.K))} {L : P.Pic Y.left}

def Model.Extends (m : Model Y L) (p : 𝟙_ _ ⟶ Y) (s : 𝟙_ _ ⟶ m.obj) : Prop :=
  p.left ≫ m.inclusion = B.η ≫ s.left

def Model.height (m : Model Y L) (s : 𝟙_ _ ⟶ m.obj) : ℝ :=
  d.degree (P.pull s.left m.line)

variable (A D : AV B.K) (L : P.Pic (A.obj ⊗ D.obj).left)

/-- Canonical height pairing for the Poincaré bundle, via Weil heights
(model definition, natural logs). We use the sign for the bundle itself,
not its inverse; sign is immaterial for the absolute regulator. -/
structure NT (h : A.points →+ D.points →+ ℝ) : Prop where
  existence : Nonempty (Model (A.obj ⊗ D.obj) L)
  sections (m : Model (A.obj ⊗ D.obj) L) (p : 𝟙_ _ ⟶ A.obj ⊗ D.obj) :
    ∃! s, m.Extends p s
  limit (m : Model (A.obj ⊗ D.obj) L) (x : A.points) (y : D.points)
      (s : ℕ → (𝟙_ _ ⟶ m.obj)) :
    (∀ n, m.Extends (lift (n • x).toMul (n • y).toMul) (s n)) →
    Tendsto (fun n => m.height d (s n) / (n : ℝ)^2) atTop (𝓝 (h x y))

end Height

variable {K : Type} [Field K]

def AV.rank (A : AV K) := Module.finrank ℤ A.points

def AV.tor (A : AV K) := Submodule.torsion ℤ A.points

def BasisModTor (A : AV K) {n : ℕ} (x : Fin n → A.points) : Prop :=
  ∃ b : Module.Basis (Fin n) ℤ (A.points ⧸ A.tor), ∀ i, A.tor.mkQ (x i) = b i

/-- Absolute determinant (also for rank zero: empty determinant). -/
def Regulator (A D : AV K) (h : A.points →+ D.points →+ ℝ) (r : ℝ) : Prop :=
  ∃ (x : Fin A.rank → A.points) (y : Fin A.rank → D.points),
    BasisModTor A x ∧ BasisModTor D y ∧
    r = |(Matrix.of (fun i j => h (x i) (y j))).det|

end Heights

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

/-! ## The L-function via inertia invariants -/

section LSeries

attribute [-instance] instCommCStarAlgebraComplex RCLike.innerProductSpace
attribute [-instance] Module.Flat.isTorsionFree IsDomain.of_isSimpleRing

variable {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Reduction (ℓ : ℕ) (n : ℕ) :
    small (ZMod (ℓ^(n+1))) ⟶ small (ZMod (ℓ^n)) :=
  AddCommGrpCat.uliftFunctor.map (X := AddCommGrpCat.of (ZMod (ℓ^(n+1))))
    (Y := AddCommGrpCat.of (ZMod (ℓ^n))) (AddCommGrpCat.ofHom
      (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ^n))).toAddMonoidHom)

/-- Adic H¹ (untwisted). -/
structure AdicOne (ℓ : ℕ) [Fact ℓ.Prime] extends Adic ℓ 1 where
  iso (X : Scheme.{0}) (n : ℕ) :
    (Const X).obj (small (ZMod (ℓ^n))) ≅ F X n
  transition (X : Scheme.{0}) (n : ℕ) :
    (iso X (n+1)).hom ≫ lower X n = (Const X).map (Reduction ℓ n) ≫ (iso X n).hom
  canonical {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) :
    (invImage f).star.map (iso Y n).hom ≫ coeff f n =
    ((invImage f).constant _).hom ≫ (iso X n).hom

variable {B : Curve} [B.Generic] [B.Completions]

namespace Curve.Place

variable (v : B.Place)

abbrev closure := AlgebraicClosure v.K

abbrev G := v.closure ≃ₐ[v.K] v.closure

abbrev integers := integralClosure v.Ohat v.closure

/-- σ^* on the residue field is an inverse to raising to m
(we use m=1 or q_v). Written using the maximal ideal in the local ring. -/
def ResidueAction (m : ℕ) (σ : v.G) : Prop :=
  ∀ x : v.integers, ∃ y : v.integers, y.val = σ x.val ∧ ¬ IsUnit (y^m - x)

def Inertia (σ : v.G) := v.ResidueAction 1 σ

def Geometric (σ : v.G) := v.ResidueAction v.q σ

scoped instance instAlgebraKK : Algebra B.K v.K := v.localization.toAlgebra

/-- Algebraic closure of K in the chosen local algebraic closure. -/
abbrev bar : Type := ↥(algebraicClosure B.K v.closure)

def onBar (σ : v.G) : v.bar ≃ₐ[B.K] v.bar :=
  algebraicClosure.algEquivOfAlgEquiv (σ.restrictScalars B.K)

variable (A : AV B.K)

abbrev geom :=
  pullback A.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap B.K v.bar)))

/-- id × Spec σ -/
def semi (σ : v.G) : v.geom A ⟶ v.geom A :=
  pullback.map _ _ _ _ (𝟙 _)
    (Spec.map (CommRingCat.ofHom (v.onBar σ).toRingEquiv.toRingHom))
    (𝟙 _) (by simp) (by
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1
      ext x
      exact congrArg Subtype.val ((v.onBar σ).commutes x).symm)

def act (T : AdicOne ℓ) (σ : v.G) : Module.End ℚ_[ℓ] (T.HQ (v.geom A)) :=
  T.pullQ (v.semi A σ)

/-- Inertia invariants on geometric H¹. -/
def invSpace (T : AdicOne ℓ) : Submodule ℚ_[ℓ] (T.HQ (v.geom A)) where
  carrier := {x | ∀ σ, v.Inertia σ → v.act A T σ x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy σ h := by rw [map_add, hx σ h, hy σ h]
  smul_mem' c _ hx σ h := by rw [map_smul, hx σ h]

structure Setup : Prop where
  isAlgClosure : IsAlgClosure B.K v.bar
  localRing : IsLocalRing v.integers
  frobenius : ∃ σ, v.Geometric σ

/-- Local polynomial in rational coefficients with shifted variable.
For geometric Frobenius Φ on inertia invariants, it is det(1 - t/q_v Φ). -/
structure LocalPolynomial (T : AdicOne ℓ) (P : Polynomial ℚ) : Prop where
  finite : Module.Finite ℚ_[ℓ] (T.HQ (v.geom A))
  determinant (σ : v.G) (hσ : v.Geometric σ) :
    ∃ hs : ∀ x ∈ v.invSpace A T, v.act A T σ x ∈ v.invSpace A T,
      ∀ t : ℚ_[ℓ], (P.map (algebraMap ℚ ℚ_[ℓ])).eval t =
        LinearMap.det (1 - (t/(v.q : ℚ_[ℓ])) • (v.act A T σ).restrict hs)

end Curve.Place

abbrev AllPrimes := ∀ (ℓ : ℕ) [Fact ℓ.Prime], AdicOne ℓ

def LocalPolynomials (T : AllPrimes) (A : AV B.K) (P : B.Place → Polynomial ℚ) : Prop :=
  ∀ (v : B.Place) (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : B.K) ≠ 0 →
    v.LocalPolynomial A (T ℓ) (P v)

/-- Evaluate at q^{1-s}. -/
def atShift (q : ℕ) (P : Polynomial ℚ) (s : ℂ) : ℂ :=
  (P.map (algebraMap ℚ ℂ)).eval (Complex.exp ((1-s) * (Real.log q : ℂ)))

/-- L-function represented as a quotient. We only care about meromorphic
germs (values at zeros of the denominator are immaterial). -/
def L (B : Curve) (num den : Polynomial ℚ) (s : ℂ) : ℂ :=
  atShift B.q num s / atShift B.q den s

def Continuation (P : B.Place → Polynomial ℚ) (num den : Polynomial ℚ) : Prop :=
  den ≠ 0 ∧
  ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    (∀ v, atShift v.q (P v) s ≠ 0) ∧
    atShift B.q den s ≠ 0 ∧
    L B num den s ≠ 0 ∧
    HasProd (fun v => (atShift v.q (P v) s)⁻¹) (L B num den s)

end LSeries

/-! ## The Néron model and its volume -/

section Volume

open MonoidalCategory MonObj

variable {B : Curve} [B.Generic]

structure Neron (A : AV B.K) where
  obj : Over B.X
  [group : GrpObj obj]
  [comm : IsCommMonObj obj]
  smooth : Smooth obj.hom
  separated : IsSeparated obj.hom
  qc : QuasiCompact obj.hom
  incl : A.obj.left ⟶ obj.left
  generic : IsPullback incl A.obj.hom obj.hom B.η
  addition :
    pullback.map A.obj.hom A.obj.hom obj.hom obj.hom incl incl B.η
      generic.w.symm generic.w.symm ≫ μ[obj].left =
    μ[A.obj].left ≫ incl
  mapping (T : Scheme.{0}) (t : T ⟶ B.X) [Smooth t]
      (g : pullback t B.η ⟶ obj.left) :
    g ≫ obj.hom = pullback.fst t B.η ≫ t →
      ∃! f : T ⟶ obj.left, f ≫ obj.hom = t ∧ pullback.fst t B.η ≫ f = g

attribute [instance] Neron.group Neron.comm

section Lie

variable {X : Scheme.{0}}

abbrev Zar (X : Scheme.{0}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

scoped instance : HasExt.{0} (Zar X) :=
  have : IsGrothendieckAbelian.{0} (Zar X) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  inferInstance

abbrev HZar (F : Zar X) (i : ℕ) : Type := Sheaf.H F i

abbrev thick {U : X.Opens} (h : IsAffineOpen U) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X, U) (DualNumber Γ(X, U)))) ≫ h.fromSpec)

def thin (R : Type) [CommRing R] :
    Spec (.of R) ⟶ Spec (.of (DualNumber R)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)

/-- Lie algebra sheaf, as abelian sheaf.
Specify its sections over affine opens as dual-number points reducing to zero. -/
structure LieBundle (G : Over X) [GrpObj G] [IsCommMonObj G] where
  sheaf : Zar X
  tangent {U : X.Opens} (h : IsAffineOpen U) :
    sheaf.obj.obj (op U) →+ Additive (thick h ⟶ G)
  inj {U : X.Opens} (h : IsAffineOpen U) : Function.Injective (tangent h)
  image {U : X.Opens} (h : IsAffineOpen U) (p : thick h ⟶ G) :
    Additive.ofMul p ∈ Set.range (tangent h) ↔
    thin _ ≫ p.left = h.fromSpec ≫ η[G].left
  restriction {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : U ⟶ V) :
    ∃ f : DualNumber Γ(X, V) →+* DualNumber Γ(X, U),
      (∀ a, (f a).fst = X.presheaf.map i.op a.fst ∧
            (f a).snd = X.presheaf.map i.op a.snd) ∧
      ∀ s, (tangent hU (sheaf.obj.map i.op s)).toMul.left =
          Spec.map (CommRingCat.ofHom f) ≫ (tangent hV s).toMul.left

end Lie

namespace Component

variable {X S : Scheme.{0}} {k : Type} [Field k] (p : X ⟶ S) (s : Spec (.of k) ⟶ S)

abbrev geomPt :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ s

abbrev geom := pullback p (geomPt s)

def aut (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : geom p s ⟶ geom p s :=
  pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom))
    (𝟙 S) (by simp) (by
      rw [Category.comp_id, geomPt, ← Category.assoc, ← Spec.map_comp]
      congr 2
      ext x
      exact (σ.commutes x).symm)

/-- Galois-fixed geometric connected components. -/
def Fixed : Type :=
  {c : _root_.ConnectedComponents (geom p s) //
    ∀ σ (x : geom p s), _root_.ConnectedComponents.mk x = c →
      _root_.ConnectedComponents.mk (aut p s σ x) = c}

end Component

variable {A : AV B.K}

def Neron.c (M : Neron A) (v : B.Place) : ℕ :=
  Nat.card (Component.Fixed M.obj.hom (B.X.fromSpecResidueField v.x))

structure VolumeData (M : Neron A) where
  lie : LieBundle M.obj
  /-- Cohomology dimensions: we specify via cardinality q^dim. -/
  dim (i : ℕ) : ℕ
  card (i : ℕ) : Nat.card (HZar lie.sheaf i) = B.q ^ dim i
  high (i : ℕ) : 1 < i → dim i = 0
  components (v : B.Place) : M.c v ≠ 0
  support : {v : B.Place | M.c v ≠ 1}.Finite

/-- Euler characteristic of Lie M. -/
def VolumeData.χ {M : Neron A} (v : VolumeData M) : ℤ :=
  (v.dim 0 : ℤ) - v.dim 1

end Volume

/-! ## Birch and Swinnerton-Dyer -/

section Birch

open Filter MonoidalCategory MonObj
open scoped Topology

variable {B : Curve} [B.Generic] [B.Completions] (A : AV B.K)

abbrev Curve.Place.map (v : B.Place) : Spec (.of v.K) ⟶ Spec (.of B.K) :=
  Spec.map (CommRingCat.ofHom v.localization)

/-- The sheaf on the small étale site represented by A after base change. -/
structure Represented {S : Scheme.{0}} (i : S ⟶ Spec (.of B.K)) where
  sheaf : EtSh S
  sections (U : S.Etale) :
    sheaf.obj.obj (op U) ≃+ Additive (Over.mk (U.hom ≫ i) ⟶ A.obj)
  res {U V : S.Etale} (f : U ⟶ V) (s : sheaf.obj.obj (op V)) :
    (sections U (sheaf.obj.map f.op s)).toMul.left =
      f.left ≫ (sections V s).toMul.left

/-- Set up restriction maps. -/
structure Restrictions where
  globalA : Represented A (𝟙 _)
  localA (v : B.Place) : Represented A v.map
  inverseImage (v : B.Place) : InverseImage v.map
  coeff (v : B.Place) :
    (inverseImage v).star.obj globalA.sheaf ⟶ (localA v).sheaf
  canonical (v : B.Place) (U : (Spec (.of B.K)).Etale)
      (s : globalA.sheaf.obj.obj (op U)) :
    ((localA v).sections _ ((inverseImage v).onSections (coeff v) U s)).toMul.left =
      pullback.fst U.hom v.map ≫ (globalA.sections U s).toMul.left

  restriction (v : B.Place) : H globalA.sheaf 1 →+ H (localA v).sheaf 1
  pull (v : B.Place) (x : H globalA.sheaf 1) :
    restriction v x = (inverseImage v).pull (coeff v) 1 x

/-- Kernel of global to local. -/
abbrev Sha (R : Restrictions A) : AddSubgroup (H R.globalA.sheaf 1) :=
  ⨅ v, (R.restriction v).ker

/-- The predicted leading coefficient. -/
def formula (R : Restrictions A) (D : AV B.K) (reg : ℝ)
    (M : Neron A) (V : VolumeData M) : ℝ :=
  (((Nat.card (Sha A R) : ℝ) * reg) /
    ((Nat.card A.tor : ℝ) * (Nat.card D.tor : ℝ))) *
    (B.q : ℝ) ^ V.χ *
    ∏ᶠ v : B.Place, (M.c v : ℝ)

/-- Full Birch and Swinnerton-Dyer for every abelian variety over a global function field,
including finiteness of Sha, the rank identity and the leading coefficient at one. -/
theorem Comparator.birch_swinnerton_dyer :
    ∃ (P : Picard) (T : AllPrimes), ∀ B : Curve, ∃ _ : B.Good,
      letI : B.Generic := B.canonical
      ∃ (_ : B.Completions) (d : B.Degrees P),
        (∀ v : B.Place, v.Setup) ∧
        ∀ A : AV B.K, ∃ (R : Restrictions A) (V : ∀ M : Neron A, VolumeData M),
          Finite (Sha A R) ∧
          Module.Finite ℤ A.points ∧
          Finite A.tor ∧
          (∃ D F, Dual P A D F) ∧
          (∀ D F, Dual P A D F →
            A.rank = D.rank ∧
            (∃! h, NT d A D F h) ∧
            (∀ h, NT d A D F h → ∃! reg, Regulator A D h reg)) ∧
          Nonempty (Neron A) ∧
          (∃! pol, LocalPolynomials T A pol) ∧
          (∀ pol, LocalPolynomials T A pol → ∃ num den, Continuation pol num den) ∧
          ∀ D F, Dual P A D F →
          ∀ h, NT d A D F h →
          ∀ reg, Regulator A D h reg →
          ∀ pol, LocalPolynomials T A pol →
          ∀ num den, Continuation pol num den →
          ∀ M : Neron A,
            let f := L B num den
            let c : ℂ := formula A R D reg M (V M)
            Meromorphic f ∧
            meromorphicOrderAt f 1 = A.rank ∧
            c ≠ 0 ∧ Tendsto (fun s => f s / (s - 1)^A.rank) (𝓝[≠] 1) (𝓝 c) := by
  sorry

end Birch

end OAI.ArithmeticGeometry.FunctionField
