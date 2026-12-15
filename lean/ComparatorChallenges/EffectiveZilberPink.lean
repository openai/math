module

public import Mathlib

/-!
# Effective Zilber–Pink for mixed Shimura varieties

The variety and projective immersion are fixed before the algorithm is chosen.
The first result bounds the sum of degrees of all optimal subvarieties.
The second lists them, their defects and their special closures, including
for reducible locally closed inputs.
-/

@[expose] public noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance 100] InnerProductSpace.toNormedSpace
attribute [local instance 1500] Field.instIsLocalRing

section

-- Match the algebraic and order instances used by the geometric definitions.
attribute [local instance high] NormedField.toNormedCommRing
  ConditionallyCompletePartialOrderSup.toSupSet

/-! ## Varieties and points -/

namespace OAI.NumberTheory.Transcendence

abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

end OAI.NumberTheory.Transcendence

open CategoryTheory

namespace AlgebraicGeometry
universe u
variable {X S Y T : Scheme.{u}} {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

abbrev Sp (R : Type u) [CommRing R] : Scheme.{u} := Spec (.of R)

def Sp.map (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)

structure Scheme.pt (X : Scheme.{u}) (A : Type u) [CommRing A] where
  hom : Sp A ⟶ X

def Scheme.Hom.pt (f : X ⟶ Y) (x : X.pt A) : Y.pt A :=
  ⟨x.hom ≫ f⟩

namespace Sp

def pre (f : Sp B ⟶ Sp A) : A →+* B :=
  (Spec.preimage f).hom

def global : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv

end Sp

def Sp.pt (f : R →+* A) : (Sp R).pt A :=
  ⟨Sp.map f⟩

def Scheme.pt.toRingHom (x : (Sp R).pt A) : R →+* A :=
  Sp.pre x.hom

namespace Scheme
variable (X)

def Os (x : X) : Type u := X.presheaf.stalk x

instance (x : X) : CommRing (X.Os x) :=
  inferInstanceAs <| CommRing (X.presheaf.stalk x)

def germOs (U : X.Opens) (x : X) (hx : x ∈ U) : Γ(X, U) →+* X.Os x :=
  (X.presheaf.germ U x hx).hom

abbrev Raw : Type u := (x : X) → X.Os x

def RegAt (x : X) (s : X.Raw) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), ∀ y hy, s y = X.germOs U y hy t

variable {X} (f : X ⟶ Y)

def Hom.mapOs (x : X) : Y.Os (f x) →+* X.Os x :=
  (f.stalkMap x).hom

namespace pt
variable [IsLocalRing A]

def support (x : X.pt A) : X := x.hom (IsLocalRing.closedPoint A)

def evalOs (x : X.pt A) : X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom

def eval (x : X.pt A) : X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)

end pt
end Scheme

class IsSFT (f : X ⟶ S) : Prop extends
  IsSeparated f, QuasiCompact f, LocallyOfFiniteType f

abbrev Scheme.Hom.fiberPt (π : X ⟶ S) (s : S.pt R) :=
  {x : X.pt R // π.pt x = s}

structure SFT (S : Scheme.{u}) where
  X : Scheme.{u}
  π : X ⟶ S
  [sft : IsSFT π]

abbrev SchFT (R : Type u) [CommRing R] := SFT (Sp R)

namespace SFT

attribute [instance] sft

abbrev pt (A : SFT S) (s : S.pt R) := A.π.fiberPt s

structure Hom (A B : SFT S) where
  hom : A.X ⟶ B.X
  «over» : hom ≫ B.π = A.π

open CategoryTheory.Limits

structure Cart (u : S ⟶ T) (A : SFT S) (B : SFT T) where
  hom : A.X ⟶ B.X
  pb : IsPullback hom A.π B.π u

abbrev ratPt (X : SchFT R) := X.pt (Sp.pt (.id R))

end SFT

namespace Scheme.Hom

def FPAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (U.ι ≫ f)

structure SmoothAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallySmooth

end Scheme.Hom

namespace Scheme.pt
variable {X : Scheme.{0}}

abbrev affineComplexTopology (R : Type) [CommRing R] : TopologicalSpace ((Sp R).pt ℂ) :=
  .induced (fun x => (x.toRingHom : R → ℂ)) inferInstance

instance complexTopology : TopologicalSpace (X.pt ℂ) :=
  ⨆ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X),
    .coinduced g.pt (affineComplexTopology R)

end Scheme.pt

attribute [local instance] MvPolynomial.gradedAlgebra

def PSpace (ι : Type) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule ι ℤ)

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff

abbrev Cn (n : ℕ) := Fin n → ℂ

inductive Reg where
| smooth
| hol

def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

def ModelRegAt {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    (k : Reg) (f : E → F) (x : E) : Prop := match k with
  | .smooth => SmoothNear f x
  | .hol => AnalyticAt ℂ f x

open AlgebraicGeometry

abbrev CP (ι : Type) := (PSpace ι).pt ℂ

end OAI.NumberTheory.Transcendence.Analytic

/-! ## Matrix groups over ℚ -/

namespace OAI.NumberTheory.Transcendence.Groups
open Set Matrix

class Preaffine (X : Type) where
  coords (X) : Subalgebra ℂ (X → ℂ)

export Preaffine (coords)

def Regular {X Y : Type} [Preaffine X] [Preaffine Y] (f : X → Y) : Prop :=
  ∀ ⦃g : Y → ℂ⦄, g ∈ coords Y → g ∘ f ∈ coords X

def functionPull {X Y : Type} (f : X → Y) : (Y → ℂ) →ₐ[ℂ] (X → ℂ) :=
  AlgHom.pi (fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (f x))

instance : Preaffine ℂ where
  coords := Algebra.adjoin ℂ {(id : ℂ → ℂ)}

instance {X Y : Type} [Preaffine X] [Preaffine Y] : Preaffine (X × Y) where
  coords := (coords X).map (functionPull Prod.fst) ⊔ (coords Y).map (functionPull Prod.snd)

instance {ι : Type} {X : ι → Type} [∀ i, Preaffine (X i)] : Preaffine (∀ i, X i) where
  coords := ⨆ i : ι, (coords (X i)).map (functionPull (fun x => x i))

instance {m n X : Type} [Preaffine X] : Preaffine (Matrix m n X) :=
  inferInstanceAs (Preaffine (m → n → X))

@[implicit_reducible]
def Preaffine.induced {X Y : Type} [Preaffine Y] (f : X → Y) : Preaffine X where
  coords := (coords Y).map (functionPull f)

instance {X : Type} [Preaffine X] {p : X → Prop} : Preaffine (Subtype p) :=
  .induced Subtype.val

instance {X : Type} [Monoid X] [Preaffine X] : Preaffine Xˣ :=
  .induced fun (u : Xˣ) => ((u : X), (↑(u⁻¹) : X))

@[implicit_reducible]
def zariski (X : Type) [Preaffine X] : TopologicalSpace X :=
  TopologicalSpace.generateFrom (Set.range (fun f : coords X => {x | f.val x ≠ 0}))

section

variable {X : Type} [Preaffine X]

def ZClosed (s : Set X) : Prop := @IsClosed X (zariski X) s

def ZConnected (s : Set X) : Prop := @IsConnected X (zariski X) s

end

abbrev GalC := ℂ ≃+* ℂ

class HasSigma (X : Type) where
  twist : GalC → X → X
  twist_refl (x : X) : twist (.refl _) x = x
  twist_trans (σ τ : GalC) (x : X) : twist (σ.trans τ) x = twist τ (twist σ x)

export HasSigma (twist twist_refl twist_trans)

instance : HasSigma ℂ where
  twist σ x := σ x
  twist_refl _ := rfl
  twist_trans _ _ _ := rfl

instance {X Y : Type} [HasSigma X] [HasSigma Y] : HasSigma (X × Y) where
  twist σ p := (twist σ p.1, twist σ p.2)
  twist_refl _ := Prod.ext (twist_refl _) (twist_refl _)
  twist_trans _ _ _ := Prod.ext (twist_trans _ _ _) (twist_trans _ _ _)

instance {ι : Type} {X : ι → Type} [∀ i, HasSigma (X i)] : HasSigma (∀ i, X i) where
  twist σ x i := twist σ (x i)
  twist_refl _ := funext fun _ => twist_refl _
  twist_trans _ _ _ := funext fun _ => twist_trans _ _ _

instance {m n X : Type} [HasSigma X] : HasSigma (Matrix m n X) :=
  inferInstanceAs (HasSigma (m → n → X))

instance : HasSigma ℂˣ where
  twist σ u := Units.map σ.toRingHom.toMonoidHom u
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl

instance {n : Type} [Fintype n] [DecidableEq n] : HasSigma (GL n ℂ) where
  twist σ g := GeneralLinearGroup.map σ.toRingHom g
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl

def Fixes (σ : GalC) (K : Type) [Field K] [Algebra K ℂ] : Prop :=
  ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ x

theorem Fixes.rat (σ : GalC) : Fixes σ ℚ := by
  intro x
  rw [eq_ratCast, map_ratCast]

section

variable (K : Type) [Field K] [Algebra K ℂ]
variable {X Y : Type} [HasSigma X] [HasSigma Y]

def DefinedOver (s : Set X) : Prop :=
  ∀ σ : GalC, Fixes σ K → MapsTo (twist σ) s s

end

open Module
variable {X : Type} [Preaffine X]

def zsTan (x : X) : Submodule ℂ (Dual ℂ (coords X)) where
  carrier := {D | ∀ f g, D (f * g) = D f * g.val x + f.val x * D g}
  zero_mem' _ _ := by simp
  add_mem' {_ _} h₁ h₂ f g := by
    simp only [LinearMap.add_apply, h₁ f g, h₂ f g, add_mul, mul_add]
    exact add_add_add_comm _ _ _ _
  smul_mem' a _ h f g := by
    rw [LinearMap.smul_apply, h, smul_add,
      ← smul_mul_assoc, ← mul_smul_comm]
    rfl

def ZTangent (x : X) : Type := zsTan x

namespace ZTangent
variable {x : X}

instance : AddCommGroup (ZTangent x) := inferInstanceAs (AddCommGroup (zsTan x))

instance : Module ℂ (ZTangent x) := inferInstanceAs (Module ℂ (zsTan x))

def toDual : ZTangent x →ₗ[ℂ] Dual ℂ (coords X) := (zsTan x).subtype

open Classical in
def eval (D : ZTangent x) (f : X → ℂ) : ℂ :=
  if h : f ∈ coords X then toDual D ⟨f, h⟩ else 0

end ZTangent

section
variable {K L n : Type*} [Field K] [Fintype n] [DecidableEq n]

def IsUnip (g : GL n K) : Prop := IsNilpotent (g.val - 1)

def Unipotent (G : Subgroup (GL n K)) : Prop := ∀ ⦃g⦄, g ∈ G → IsUnip g

end

open Matrix Set
variable {n : Type} [Fintype n] [DecidableEq n]

def unipotentRadical (G : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  sSup {N | N ≤ G ∧ G ≤ Subgroup.normalizer N ∧ Unipotent N}

def subpoints (G : Subgroup (GL n ℂ)) (R : Type*) [CommRing R] [Algebra R ℂ] : Subgroup G :=
  (GeneralLinearGroup.map (algebraMap R ℂ) : GL n R →* GL n ℂ).range.subgroupOf G

def glEntries {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]
    (g : GL n R) : Bool × n × n → R
  | (false, i, j) => g.val i j
  | (true, i, j) => (g⁻¹).val i j

end OAI.NumberTheory.Transcendence.Groups

namespace OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix

/-- Linear algebraic group over ℚ.

The closed matrix group is defined over ℚ by Galois invariance. -/
structure QGrp where
  n : Type
  [finite : Fintype n]
  [dec : DecidableEq n]
  sub : Subgroup (GL n ℂ)
  closed : ZClosed (sub : Set (GL n ℂ))
  rational : DefinedOver ℚ (sub : Set (GL n ℂ))

attribute [instance] QGrp.finite QGrp.dec

abbrev cc : GalC := Complex.conjAe.toRingEquiv

namespace QGrp

instance : CoeSort QGrp Type := ⟨fun G => G.sub⟩

variable (G : QGrp)

abbrev Mat := Matrix G.n G.n ℂ

def gal (σ : GalC) (g : G) : G :=
  ⟨twist σ g.val, G.rational σ (.rat _) g.property⟩

abbrev pts (R : Type) [CommRing R] [Algebra R ℂ] : Subgroup G := subpoints G.sub R

abbrev Conn : Prop := ZConnected (G.sub : Set (GL G.n ℂ))

abbrev W := unipotentRadical G.sub

structure Hom (G H : QGrp) where
  hom : G →* H
  regular : Regular hom
  gal (σ g) : hom (G.gal σ g) = H.gal σ (hom g)

instance {G H : QGrp} : CoeFun (G.Hom H) (fun _ => G → H) := ⟨fun f => f.hom⟩

/-- Projection onto quotient by N. -/
def Hom.QuotientBy {G H : QGrp} (f : G.Hom H) (N : Subgroup (GL G.n ℂ)) : Prop :=
  Function.Surjective f ∧ ∀ g : G, f g = 1 ↔ g.val ∈ N

/-- Projection onto the adjoint quotient. -/
def Hom.Adjoint {G H : QGrp} (f : G.Hom H) : Prop :=
  Function.Surjective f ∧ ∀ g : G, f g = 1 ↔ g ∈ Subgroup.center G.sub

def CompactType : Prop := IsCompact (G.pts ℝ : Set G)

/-- No nontrivial ℚ-direct factor of compact type. -/
def NoCompactFactor : Prop :=
  ∀ (H : QGrp) (q : G.Hom H) (ι : H.Hom G),
    (∀ h, q (ι h) = h) → (∀ h g, q g = 1 → Commute (ι h) g) → H.CompactType → Subsingleton H

/-- Conjugation by the real point t is an involution and twisting the real
structure by it gives a compact form. -/
def Cartan (t : G) : Prop :=
  t * t ∈ Subgroup.center G.sub ∧ IsCompact {g | t * G.gal cc g * t⁻¹ = g}

/-- Action by automorphisms (all over ℚ). -/
structure Acts (T B : QGrp) where
  act : T →* MulAut B
  regular : Regular (Function.uncurry (fun t b => act t b))
  gal (σ t b) : act (T.gal σ t) (B.gal σ b) = B.gal σ (act t b)

end QGrp

/-- Complex points of Deligne's torus. -/
abbrev SDel := ℂˣ × ℂˣ

def iDel : SDel :=
  let i := Units.mk0 Complex.I Complex.I_ne_zero
  (i, -i)

/-- Pointwise homomorphism. -/
structure Hodge (G : QGrp) where
  hom : SDel →* G
  regular : Regular hom

instance {G : QGrp} : CoeFun (Hodge G) (fun _ => SDel → G) := ⟨fun h => h.hom⟩

def char (p q : ℤ) (s : SDel) : ℂ :=
  (s.1 : ℂ) ^ (-p) * (s.2 : ℂ) ^ (-q)

namespace Hodge
variable {G : QGrp} (h : Hodge G)

/-- Hodge filtration on the ambient representation. -/
def F (j : ℤ) : Submodule ℂ (G.n → ℂ) :=
  ⨆ p, ⨆ (_ : j ≤ p), ⨆ q, Submodule.span ℂ
    {v | ∀ s, (h s).val.val *ᵥ v = char p q s • v}

end Hodge

/-- `G(ℝ)·U(ℂ)` (for U normal). -/
def QGrp.plus (G : QGrp) (U : Subgroup (GL G.n ℂ)) : Subgroup G :=
  G.pts ℝ ⊔ U.subgroupOf G.sub

end OAI.AlgebraicGeometry.ZilberPink.Pink

namespace OAI.NumberTheory.Transcendence

instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

namespace Modularity
open scoped RestrictedProduct

def GLq.O (q : Nat.Primes) : Subring ℚ_[q] := PadicInt.subring q

abbrev Af := Πʳ q : Nat.Primes, [ℚ_[q], GLq.O q]

end Modularity
end OAI.NumberTheory.Transcendence

/-! ## Encoding algebraic coefficients -/

namespace OAI.NumberTheory.Transcendence.Effective

local instance realCharZero : CharZero ℝ := inferInstance

attribute [local instance 2000] realCharZero in
local instance realAlgebraicFieldSubsemiring : SubsemiringClass (IntermediateField ℚ ℝ) ℝ :=
  inferInstance

attribute [local instance 2000] Effective.realCharZero
  Effective.realAlgebraicFieldSubsemiring

open scoped Classical

abbrev RatCode := ℤ × ℕ

def decodeRat (z : RatCode) : ℚ := z.1 / (z.2 : ℚ)

abbrev AlgCode := List RatCode × RatCode × RatCode

abbrev ComplexCode := AlgCode × AlgCode

open Polynomial in
def decodeCoeff (l : List RatCode) : Polynomial ℚ :=
  l.foldr (fun z p => C (decodeRat z) + X * p) 0

def AlgCode.describes (z : AlgCode) (x : ℝ) : Prop :=
  (decodeRat z.2.1 : ℝ) < x ∧ x < (decodeRat z.2.2 : ℝ) ∧
    Polynomial.aeval x (decodeCoeff z.1) = 0

def decodeAlg (z : AlgCode) : algebraicClosure ℚ ℝ :=
  if h : ∃! x : algebraicClosure ℚ ℝ, z.describes x then
    h.exists.choose
  else 0

open Polynomial in
theorem I_mem_qbar : Complex.I ∈ qbar := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · intro h
    simpa using congrArg (eval (0 : ℚ)) h
  · simp

attribute [local instance high] InnerProductSpace.toNormedSpace Real.normedCommRing in
def mkAlgComplex (x y : algebraicClosure ℚ ℝ) : qbar :=
  ⟨⟨x, y⟩, by
    have h (z : algebraicClosure ℚ ℝ) : ((z : ℝ) : ℂ) ∈ qbar :=
      mem_algebraicClosure_iff.mpr
        ((mem_algebraicClosure_iff.mp z.property).isIntegral.map Complex.ofRealAm).isAlgebraic
    rw [Complex.mk_eq_add_mul_I]
    exact qbar.add_mem (h x) (qbar.mul_mem (h y) I_mem_qbar)⟩

def decodeComplex (z : ComplexCode) : qbar := mkAlgComplex (decodeAlg z.1) (decodeAlg z.2)

abbrev PolyCode (α : Type) := List (List ℕ × α)

open MvPolynomial in
def decodePoly {α : Type} {R : Type*} [CommSemiring R] (dec : α → R) (n : ℕ)
    (l : PolyCode α) : MvPolynomial (Fin n) R :=
  (l.map fun p => C (dec p.2) *
    (p.1.map fun i => if h : i < n then X (⟨i, h⟩ : Fin n) else 0).prod).sum

end OAI.NumberTheory.Transcendence.Effective

namespace OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.Effective

abbrev FormulaCode := List (List (PolyCode ComplexCode × Bool))

abbrev ListCode := List (FormulaCode × ℕ × FormulaCode)

namespace FormulaCode

/-- Decoding as a disjunction of conjunctions. -/
def affine (n : ℕ) (φ : FormulaCode) : Set (Fin n → ℂ) :=
  {x | ∃ c ∈ φ, ∀ t ∈ c, MvPolynomial.aeval x (decodePoly decodeComplex n t.1) = 0 ↔ t.2 = true}

/-- The first nonzero coordinate is 1. -/
def Normalized {n : ℕ} (x : Fin n → ℂ) : Prop :=
  ∃ i, x i = 1 ∧ ∀ j, j < i → x j = 0

end FormulaCode
end OAI.AlgebraicGeometry.ZilberPink

end

-- Keep generated proof names aligned with the separate solution module.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.AlgebraicGeometry.ZilberPink.Effective

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Analytic Groups Modularity Matrix
open Pink (QGrp Hodge SDel iDel cc)

/-! ## Algebraic varieties and special closures -/

/-- The complex points of a reduced separated scheme of finite type. -/
class Variety (X : Type) where
  model : SchFT ℂ
  reduced : IsReduced model.X
  [topology : TopologicalSpace X]
  points : X ≃ₜ model.ratPt

attribute [implicit_reducible] Variety.topology
attribute [instance] Variety.topology

section
variable {X Y : Type} [a : Variety X] [b : Variety Y]

def Induces (f : X → Y) (g : SFT.Hom a.model b.model) : Prop :=
  ∀ x, g.hom.pt (a.points x).val = (b.points (f x)).val

def Morphism (f : X → Y) : Prop :=
  ∃ g, Induces f g

def Immersion (f : X → Y) : Prop :=
  ∃ g, Induces f g ∧ IsImmersion g.hom

def support (x : X) : a.model.X := (a.points x).val.support

@[implicit_reducible] def zariskiTopology (X : Type) [Variety X] : TopologicalSpace X :=
  .induced support inferInstance

/-- Zariski closed. -/
def ZC (s : Set X) : Prop := @IsClosed X (zariskiTopology X) s

/-- Zariski open. -/
def ZO (s : Set X) : Prop := @IsOpen X (zariskiTopology X) s

/-- Irreducible. -/
def ZI (s : Set X) : Prop := @IsIrreducible X (zariskiTopology X) s

/-- Zariski locally closed. -/
def ZLC (s : Set X) : Prop := @IsLocallyClosed X (zariskiTopology X) s

/-- Closure. -/
def zcl (s : Set X) : Set X := @closure X (zariskiTopology X) s

/-- Closure inside the scheme. -/
def schClosure (s : Set X) : Set a.model.X := closure (support '' s)

/-- Dimension of the closure, taken to be zero for the empty set. -/
def dimZ (s : Set X) : ℕ :=
  ((topologicalKrullDim (schClosure s)).unbotD 0).toNat

/-- Descent of the model to the algebraic numbers. -/
class Form (X : Type) [v : Variety X] where
  model : SchFT qbar
  baseChange : SFT.Cart (Sp.map (algebraMap qbar ℂ)) v.model model

variable [u : Form X] [v : Form Y]

def algebraicPoint (x : X) : u.model.X.pt ℂ :=
  u.baseChange.hom.pt (a.points x).val

def AlgebraicMap (f : X → Y) : Prop :=
  ∃ g : SFT.Hom u.model v.model, ∀ x, g.hom.pt (algebraicPoint x) = algebraicPoint (f x)

end

section
variable {S : Type} [Variety S]

variable (special : Set S → Prop)

/-- Special closure of `Z` (meeting its specification on irreducible inputs). -/
def specialClosure (Z : Set S) : Set S :=
  ⋂ W, ⋂ (_ : special W) (_ : zcl Z ⊆ W), W

/-- Special subvarieties are closed and irreducible. Each irreducible set
has a least special subvariety containing it. -/
structure SpecialSpec : Prop where
  irr : ∀ W, special W → ZI W
  closed : ∀ W, special W → ZC W
  least : ∀ Z, ZI Z →
    IsLeast {W | special W ∧ zcl Z ⊆ W} (specialClosure special Z)

def amplitude (Z : Set S) : ℕ :=
  dimZ (specialClosure special Z)

def defect (Z : Set S) : ℕ :=
  amplitude special Z - dimZ Z

/-- A relatively closed irreducible subset of Y is optimal if every strictly
larger such subset has greater defect. The comparison uses integer differences. -/
structure Optimal (Y Z : Set S) : Prop where
  irr : ZI Z
  closed : zcl Z ∩ Y = Z
  lt (W : Set S) : ZI W → zcl W ∩ Y = W → Z ⊂ W →
    (amplitude special Z : ℤ) - dimZ Z < (amplitude special W : ℤ) - dimZ W

end

/-! ## Mixed Shimura data -/

/-- Characters generate the coordinate ring of a torus. -/
def Torus {n : Type} [Fintype n] [DecidableEq n] (T : Subgroup (GL n ℂ)) : Prop :=
  ZClosed (T : Set (GL n ℂ)) ∧ ZConnected (T : Set (GL n ℂ)) ∧
    Algebra.adjoin ℂ ((fun χ : T →* ℂˣ => fun t => (χ t : ℂ)) '' {χ | Regular χ}) = coords T

namespace GroupsOverQ
variable (G : QGrp)

/-- ℚ-split torus (all characters are rational). -/
def SplitTorus : Prop :=
  Torus G.sub ∧
  ∀ χ : G →* ℂˣ, Regular χ → ∀ σ g, χ (G.gal σ g) = twist σ (χ g)

/-- Torus, almost direct product of split and compact. -/
def MixedTorus : Prop :=
  Torus G.sub ∧
  ∃ (S C : QGrp) (a : S.Hom G) (b : C.Hom G),
    SplitTorus S ∧ Torus C.sub ∧ C.CompactType ∧
    Function.Injective a ∧ Function.Injective b ∧
    (∀ g, ∃ s t, a s * b t = g) ∧ (Set.range a ∩ Set.range b).Finite

/-- The action of the center of the reductive quotient on N/K factors
through a mixed torus. Here q is the reductive quotient, j is the inclusion
of its center, ι identifies H with N and p presents the quotient N/K. -/
def Through (N K : Subgroup (GL G.n ℂ)) : Prop :=
  ∀ (R Z H B : QGrp)
    (q : G.Hom R) (j : Z.Hom R) (ι : H.Hom G) (p : H.Hom B),
    q.QuotientBy G.W →
    Function.Injective j → (∀ r, r ∈ Set.range j ↔ r ∈ Subgroup.center R.sub) →
    Function.Injective ι → (∀ g : G, g ∈ Set.range ι ↔ g.val ∈ N) →
    Function.Surjective p → (∀ h, p h = 1 ↔ (ι h).val ∈ K) →
    ∃ (T : QGrp) (α : Z.Hom T) (a : T.Acts B), MixedTorus T ∧
      ∀ z g, q g = j z → ∀ h h', g * ι h * g⁻¹ = ι h' →
        a.act (α z) (p h) = p h'

end GroupsOverQ

/-- The Lie algebra as matrices obtained by differentiating the entries at the identity. -/
def tangentSpace {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ)) :
    Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ (Set.range (fun D : ZTangent (1 : G) =>
    Matrix.of fun i j => D.eval fun g => g.val.val i j))

section
variable {G : QGrp} (h : Hodge G)

def adjEig (p q : ℤ) : Submodule ℂ G.Mat :=
  Submodule.span ℂ {A | A ∈ tangentSpace G.sub ∧ ∀ s,
    (h s).val.val * A * ((h s).val⁻¹).val = Pink.char p q s • A}

def adjW (n : ℤ) : Submodule ℂ G.Mat :=
  ⨆ p, ⨆ q, ⨆ (_ : p + q ≤ n), adjEig h p q

def adjF (j : ℤ) : Submodule ℂ G.Mat :=
  ⨆ p, ⨆ (_ : j ≤ p), ⨆ q, adjEig h p q

def Types : Prop :=
  ∀ p q, adjEig h p q ≠ ⊥ → -1 ≤ p ∧ -1 ≤ q ∧ p + q ≤ 0

def Weights (U : Subgroup (GL G.n ℂ)) : Prop :=
  ∀ n, adjW h n =
    if n < -2 then ⊥
    else if n = -2 then tangentSpace U
    else if n = -1 then tangentSpace G.W
    else tangentSpace G.sub

/-- The weight filtration is rational and the induced Hodge filtration
is opposed to its conjugate on each weight grade. -/
def MHS : Prop :=
  (∀ n, DefinedOver ℚ (adjW h n : Set G.Mat)) ∧
  ∀ n p : ℤ,
    let A := adjW h (n-1) ⊔ (adjW h n ⊓ adjF h p)
    let B := adjW h (n-1) ⊔ (adjW h n ⊓
      Submodule.span ℂ (twist cc '' (adjF h (n+1-p) : Set G.Mat)))
    A ⊔ B = adjW h n ∧ A ⊓ B = adjW h (n-1)

structure Good (h : Hodge G) (U : Subgroup (GL G.n ℂ)) : Prop where
  real_mod (s : SDel) :
    ((G.gal cc (h s))⁻¹ * h (twist cc s.swap)).val ∈ U
  central (g : G) (z : ℂˣ) :
    (h (z,z) * g * (h (z,z))⁻¹ * g⁻¹).val ∈ G.W
  mhs : MHS h
  types : Types h
  weights : Weights h U
  pure_adj (R A : QGrp) (q : G.Hom R) (a : R.Hom A) :
    q.QuotientBy G.W → a.Adjoint →
      A.Cartan (a (q (h iDel))) ∧ A.NoCompactFactor

end

/-- Pink mixed Shimura datum. -/
structure Datum where
  P : QGrp
  conn : P.Conn
  U : Subgroup (GL P.n ℂ)
  closedU : ZClosed (U : Set (GL P.n ℂ))
  ratU : DefinedOver ℚ (U : Set (GL P.n ℂ))
  normalU : P.sub ≤ Subgroup.normalizer (U : Set (GL P.n ℂ))
  leU : U ≤ P.W
  X : Type
  [act : MulAction (P.plus U) X]
  transitive (x y : X) : ∃ g : P.plus U, g • x = y
  h : X → Hodge P
  equivariant (g : P.plus U) (x : X) (s : SDel) :
    h (g • x) s = g.val * h x s * g.val⁻¹
  finite (y) : (h ⁻¹' {y}).Finite
  good : ∃ x, Good (h x) U
  throughU : GroupsOverQ.Through P U ⊥
  throughV : GroupsOverQ.Through P P.W U
  [top : TopologicalSpace X]
  quotient (x : X) : Topology.IsQuotientMap (fun g : P.plus U => g • x)

attribute [instance] Datum.act Datum.top

namespace Datum

abbrev plus (D : Datum) := D.P.plus D.U

/-- Pink morphism. -/
structure Hom (D E : Datum) where
  φ : D.P.Hom E.P
  plus_mem (g : D.plus) : φ g.val ∈ E.plus
  map : D.X → E.X
  equivariant (g : D.plus) (x : D.X) :
    map (g • x) = (⟨_, plus_mem g⟩ : E.plus) • map x
  compat (x) (s) : E.h (map x) s = φ (D.h x s)

def Hom.Emb {D E : Datum} (f : D.Hom E) : Prop :=
  Function.Injective f.φ ∧ Function.Injective f.map

end Datum

/-! ## Finite adeles

Specify the adelic group by its rational equations. The same polynomials
give a morphism's matrix entries on complex and finite adelic points.
-/

structure AdelicPoints where
  rational : ℚ →+* Af
  group (G : QGrp) : Subgroup (GL G.n Af)
  equations (G : QGrp) (x : GL G.n Af) :
    x ∈ group G ↔ ∀ p : MvPolynomial (Bool × G.n × G.n) ℚ,
      (∀ g : G, MvPolynomial.aeval (glEntries g.val) p = 0) →
        p.eval₂ rational (glEntries x) = 0
  diag (G : QGrp) : G.pts ℚ → group G
  diagonal (G : QGrp) (g : G.pts ℚ) (x : GL G.n ℚ) :
    GeneralLinearGroup.map (algebraMap ℚ ℂ) x = g.val.val →
      (diag G g).val = GeneralLinearGroup.map rational x
  map {G H : QGrp} : G.Hom H → group G → group H
  coordinates {G H : QGrp} (f : G.Hom H) (i : Bool × H.n × H.n) :
    ∃ p : MvPolynomial (Bool × G.n × G.n) ℚ,
      (∀ g : G, glEntries (f g).val i = MvPolynomial.aeval (glEntries g.val) p) ∧
      ∀ x : group G, glEntries (map f x).val i = p.eval₂ rational (glEntries x.val)

/-- Compact open subgroups of the finite adelic group. -/
def Level (A : AdelicPoints) (D : Datum) : Type :=
  {K : Subgroup (A.group D.P) // IsCompact (K : Set (A.group D.P)) ∧ IsOpen (K : Set (A.group D.P))}

/-! ## The analytic quotient -/

/-- The two kinds of plots used to test holomorphic maps. -/
abbrev TestPlots (X : Type) := Reg → {n : ℕ} → (Cn n → X) → Cn n → Prop

/-- Plots on the complex points of a variety, tested on regular functions. -/
def varietyPlots {S : Type} [v : Variety S] : TestPlots S :=
  fun k {_} p z =>
    let u := fun w => (v.points (p w)).val
    ∀ᶠ w in 𝓝 z, ContinuousAt (fun t => (u t).support) w ∧
      ∀ f : v.model.X.Raw, v.model.X.RegAt (u w).support f →
        ModelRegAt k (fun t => (u t).eval f) w

/-- Plots in the domain are locally represented by matrices moving a Hodge flag. -/
def domainPlots (D : Datum) : TestPlots D.X :=
  fun k {n} p z =>
    ContinuousAt p z ∧ ∃ g : Cn n → GL D.P.n ℂ, g z = 1 ∧
      (∀ i j, ModelRegAt k (fun t => (g t).val i j) z) ∧
      ∀ᶠ t in 𝓝 z, ∀ j v, v ∈ (D.h (p z)).F j ↔ (g t).val *ᵥ v ∈ (D.h (p t)).F j

def HolomorphicAt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : TestPlots X) (q : TestPlots Y) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ k n (u : Cn n → X) t,
    u t = y → p k u t → q k (f ∘ u) t

/-- A normal quasi-projective algebraic model of the double quotient.
Where the projection is a local homeomorphism its image is smooth and
it has a local holomorphic inverse. -/
structure Space (A : AdelicPoints) (D : Datum) (K : Level A D) where
  carrier : Type
  [varInst : Variety carrier]
  normal : ∀ x, IsDomain (varInst.model.X.Os x) ∧ IsIntegrallyClosed (varInst.model.X.Os x)
  embedding : ∃ (ι : Type) (_ : Finite ι) (g : varInst.model.X ⟶ PSpace ι),
    IsImmersion (prod.lift varInst.model.π g)
  proj : A.group D.P → D.X → carrier
  quotient : IsQuotientMap (Function.uncurry proj)
  proj_eq (x y : D.X) (a b : A.group D.P) :
    proj a x = proj b y ↔
      ∃ (g : D.P.pts ℚ) (h : g.val ∈ D.plus),
        (⟨g.val, h⟩ : D.plus) • x = y ∧ b⁻¹ * A.diag D.P g * a ∈ K.val
  hol (a x) : HolomorphicAt (domainPlots D) varietyPlots (proj a) x
  local_iso (a x) : IsLocalHomeomorphOn (proj a) ({x} : Set D.X) →
    varInst.model.π.SmoothAt (support (proj a x)) ∧
    ∃ g, HolomorphicAt varietyPlots (domainPlots D) g (proj a x) ∧
      g ∘ proj a =ᶠ[𝓝 x] id ∧ proj a ∘ g =ᶠ[𝓝 (proj a x)] id

attribute [instance] Space.varInst
instance {A : AdelicPoints} {D : Datum} {K : Level A D} : CoeSort (Space A D K) Type :=
  ⟨Space.carrier⟩

/-- Compatibility of the algebraic models under Hecke translations and maps of data. -/
structure System (A : AdelicPoints) where
  S (D : Datum) (K : Level A D) : Space A D K
  hecke (D : Datum) (K L : Level A D) (r : A.group D.P)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    S D K → S D L
  morph_hecke (D : Datum) (K L : Level A D) (r : A.group D.P)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    Morphism (hecke D K L r h)
  hecke_proj (D : Datum) (K L : Level A D) (r : A.group D.P)
    (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) (a x) :
    hecke D K L r h ((S D K).proj a x) = (S D L).proj (a*r) x
  map {D E : Datum} (f : D.Hom E) (K : Level A D) (L : Level A E)
    (h : ∀ k ∈ K.val, A.map f.φ k ∈ L.val) :
    S D K → S E L
  morph_map {D E : Datum} (f : D.Hom E) (K : Level A D) (L : Level A E)
    (h : ∀ k ∈ K.val, A.map f.φ k ∈ L.val) : Morphism (map f K L h)
  map_proj {D E : Datum} (f : D.Hom E) (K : Level A D) (L : Level A E)
    (h : ∀ k ∈ K.val, A.map f.φ k ∈ L.val) (a x) :
    map f K L h ((S D K).proj a x) = (S E L).proj (A.map f.φ a) (f.map x)

/-- A map from a Shimura subdatum followed by a Hecke translation. -/
structure FromSub {A : AdelicPoints} (E : Datum) (L : Level A E) where
  D : Datum
  K : Level A D
  K' : Level A E
  f : D.Hom E
  emb : f.Emb
  r : A.group E.P
  hf : ∀ k ∈ K.val, A.map f.φ k ∈ K'.val
  hr : ∀ k ∈ K'.val, r⁻¹ * k * r ∈ L.val

variable {A : AdelicPoints}

def FromSub.map {E : Datum} {L : Level A E} (e : FromSub E L) (s : System A) :
    s.S e.D e.K → s.S E L :=
  s.hecke E e.K' L e.r e.hr ∘ s.map e.f e.K e.K' e.hf

/-- Special subvariety. -/
def System.Special (s : System A) (E : Datum) (L : Level A E) (Z : Set (s.S E L)) : Prop :=
  ∃ (e : FromSub E L) (z : s.S e.D e.K), Z = e.map s '' connectedComponent z

/-- Pink's canonical model condition over the algebraic numbers
(Definition 11.5). The torus clause allows a choice of model on the source. -/
structure Canonical (s : System A) (E : Datum) where
  form (L : Level A E) : Form (s.S E L)
  hecke (K L : Level A E) (r : A.group E.P) (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    letI := form K
    letI := form L
    AlgebraicMap (s.hecke E K L r h)
  torus (D : Datum) (f : D.Hom E) (K : Level A D) (L : Level A E)
      (h : ∀ k ∈ K.val, A.map f.φ k ∈ L.val) :
    Torus D.P.sub → f.Emb →
      ∃ _form : Form (s.S D K),
        letI := form L
        AlgebraicMap (s.map f K L h)

/-- A union of connected components, with its special subvarieties. -/
def Mixed (S : Type) [Variety S] (special : Set S → Prop) : Prop :=
  ∃ (A : AdelicPoints) (s : System A) (D : Datum) (K : Level A D) (ι : S → s.S D K),
    Immersion ι ∧ ZC (Set.range ι) ∧ ZO (Set.range ι) ∧
    ∀ Z, special Z ↔ s.Special D K (ι '' Z)

/-- The corresponding requirement over the algebraic numbers. -/
def CanonicalModel (S : Type) [Variety S] [Form S] (special : Set S → Prop) : Prop :=
  ∃ (A : AdelicPoints) (s : System A) (D : Datum) (C : Canonical s D)
      (K : Level A D) (ι : S → s.S D K),
    letI := C.form K
    Immersion ι ∧ AlgebraicMap ι ∧ ZC (Set.range ι) ∧ ZO (Set.range ι) ∧
    ∀ Z, special Z ↔ s.Special D K (ι '' Z)

/-! ## Projective immersions, degrees and equations -/

section
variable {n : ℕ} {S : Type} [v : Variety S]

/-- A projective immersion over ℂ induces the indicated map of points. -/
def ProjectiveImmersion (j : S → CP (Fin n)) : Prop :=
  ∃ g : v.model.X ⟶ Sp ℂ ⨯ PSpace (Fin n), g ≫ prod.fst = v.model.π ∧ IsImmersion g ∧
    ∀ x, (g ≫ prod.snd).pt (v.points x).val = j x

def OverAlgebraicNumbers [u : Form S] (j : S → CP (Fin n)) : Prop :=
  ∃ g : u.model.X ⟶ Sp qbar ⨯ PSpace (Fin n), g ≫ prod.fst = u.model.π ∧
    ∀ x, (g ≫ prod.snd).pt (algebraicPoint x) = j x

attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial

local notation "𝒜" => homogeneousSubmodule (Fin n) ℤ

/-- The i-th standard open and its section Xⱼ/Xᵢ. -/
def ratioSection (i j : Fin n) : Σ U : (PSpace (Fin n)).Opens, Γ(PSpace (Fin n), U) :=
  ⟨Proj.basicOpen 𝒜 (X i), Proj.awayToSection 𝒜 (X i) (HomogeneousLocalization.mk
    ⟨1, ⟨X j, isHomogeneous_X _ _⟩, ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩)⟩

def Represents (x : CP (Fin n)) (v : Fin n → ℂ) : Prop :=
  ∃ i, IsUnit (v i) ∧ ∀ j,
    let r := ratioSection i j
    ∃ h : ⊤ ≤ x.hom ⁻¹ᵁ r.1, v i * Sp.global.symm (x.hom.appLE _ _ h r.2) = v j

@[implicit_reducible] def projectiveTopology (n : ℕ) : TopologicalSpace (CP (Fin n)) :=
  .induced (fun x => (⟨prod.lift (Sp.pt (RingHom.id ℂ)).hom x.hom⟩ :
    (Sp ℂ ⨯ PSpace (Fin n)).pt ℂ).support) inferInstance

/-- Rank of restriction of degree-d forms to the affine cone over the closure. -/
def hilbert (s : Set (CP (Fin n))) (d : ℕ) : ℕ :=
  let cone := {v | ∃ x ∈ @closure _ (projectiveTopology n) s, Represents x v}
  let ev : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (cone → ℂ) :=
    LinearMap.pi (fun v => (MvPolynomial.aeval v.val).toLinearMap)
  Module.finrank ℂ ((MvPolynomial.homogeneousSubmodule (Fin n) ℂ d).map ev)

def degree (s : Set (CP (Fin n))) : ℕ :=
  let p := Classical.epsilon fun p : Polynomial ℚ => ∀ᶠ d : ℕ in atTop, p.eval (d : ℚ) = hilbert s d
  ⌊p.leadingCoeff * p.natDegree.factorial⌋₊

/-- Read a Boolean combination of polynomial equations on normalized coordinates. -/
def decode (n : ℕ) (φ : FormulaCode) : Set (CP (Fin n)) :=
  {p | ∃ x ∈ φ.affine n, FormulaCode.Normalized x ∧ Represents p x}

def decodeList (n : ℕ) (l : ListCode) :
    List (Set (CP (Fin n)) × ℕ × Set (CP (Fin n))) :=
  l.map (fun (y, d, z) => (decode n y, d, decode n z))

end

/-- Theorem 1.1. At each fixed immersion, bound the total degree of all optima. -/
theorem computable_degree_bound (S : Type) [Variety S] (special : Set S → Prop)
    (h : Mixed S special) :
    SpecialSpec special ∧
      ∀ {n : ℕ} (j : S → CP (Fin n)), ProjectiveImmersion j →
        ∃ F : ℕ → ℕ, Computable F ∧
          ∀ (d : ℕ) (Y : Set S), ZI Y → ZLC Y → degree (j '' Y) ≤ d →
            ∃ opt : Finset (Set S),
              (∀ Z, Z ∈ opt ↔ Optimal special Y Z) ∧
              ∑ Z ∈ opt, degree (j '' Z) ≤ F d := by
  sorry

/-- Theorem 1.2. List all optima, defects and special closures without repetition. -/
theorem computable_optimal_listing (S : Type) [Variety S] [Form S] [ConnectedSpace S]
    (special : Set S → Prop) (h : CanonicalModel S special) :
    SpecialSpec special ∧
      ∀ {n : ℕ} (j : S → CP (Fin n)), ProjectiveImmersion j → OverAlgebraicNumbers j →
        ∃ f : FormulaCode → ListCode, Computable f ∧
          ∀ p : FormulaCode,
            let X := j ⁻¹' decode n p
            let output := decodeList n (f p)
            ZLC X → output.Nodup ∧
              ∀ t, t ∈ output ↔
                ∃ Z, Optimal special X Z ∧
                  t = (j '' Z, defect special Z, j '' (specialClosure special Z)) := by
  sorry

end OAI.AlgebraicGeometry.ZilberPink.Effective
