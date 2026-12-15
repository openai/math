module

public import Mathlib

/-!
# Effective truncated height inequalities in bounded degree

A single partial recursive function on finite codes must halt for every promised
input. It returns a patch index, a polynomial and a positive integer constant.
The exceptional set is the complement of the patch together with the zero locus
of that polynomial on the patch. In positive dimension a second function takes
any prescribed integer constant and returns a patch index and a polynomial.

Every geometric problem admits such an input code.

The definitions occur in several modules of the library. Clearing Lean’s
auxiliary lemma cache at the corresponding boundaries keeps the names of
proofs in the definitions identical in both environments.
-/

-- Use the same instance for scheme morphisms as the solution.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-! ## Stalks, ring-valued points and affine coordinates -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

namespace Scheme

variable (X : Scheme.{u})

/-- Stalk of the structure sheaf. Synonym to help performance. -/
def Os (x : X) : Type u := X.presheaf.stalk x

instance (x : X) : CommRing (X.Os x) :=
  inferInstanceAs <| CommRing (X.presheaf.stalk x)

/-- Germ of a regular function. -/
def germOs (U : X.Opens) (x : X) (hx : x ∈ U) : Γ(X, U) →+* X.Os x :=
  (X.presheaf.germ U x hx).hom

/-- Raw functions take values in the stalk. -/
abbrev Raw : Type u := (x : X) → X.Os x

/-- Regularity of a raw function at a point. -/
def RegAt (x : X) (s : X.Raw) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), ∀ y hy, s y = X.germOs U y hy t

def RegOn (U : Set X) (s : X.Raw) : Prop :=
  ∀ x ∈ U, X.RegAt x s

def unitOpen (s : X.Raw) : X.Opens :=
  ⟨interior {x | IsUnit (s x)}, isOpen_interior⟩

variable {X} {Y : Scheme.{u}} (f : X ⟶ Y)

/-- Stalk map. -/
def Hom.mapOs (x : X) : Y.Os (f x) →+* X.Os x :=
  (f.stalkMap x).hom

/-- Pullback of raw functions. -/
def Hom.rawMap : Y.Raw →+* X.Raw where
  toFun s x := f.mapOs x (s (f x))
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

end Scheme

section

variable {X Y : Scheme.{u}}
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

/-- Sp is shorthand for Spec of an unbundled commutative ring. -/
abbrev Sp (R : Type u) [CommRing R] : Scheme.{u} := Spec (.of R)

/-- Induced morphism of schemes between spectra of unbundled rings. -/
def Sp.map (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)

/-- An A-valued point of X is a morphism from Spec A to X. -/
structure Scheme.pt (X : Scheme.{u}) (A : Type u) [CommRing A] where
  hom : Sp A ⟶ X

/-- The map on points induced by a morphism of schemes. -/
def Scheme.Hom.pt (f : X ⟶ Y) (x : X.pt A) : Y.pt A :=
  ⟨x.hom ≫ f⟩

/-- Action of ring maps on points of X. -/
def Scheme.pt.map (x : X.pt A) (f : A →+* B) : X.pt B :=
  ⟨Sp.map f ≫ x.hom⟩

namespace Sp

/-- Extract the ring homomorphism corresponding to a morphism
between unbundled affine schemes. -/
def pre (f : Sp B ⟶ Sp A) : A →+* B :=
  (Spec.preimage f).hom

end Sp

def Sp.pt (f : R →+* A) : (Sp R).pt A :=
  ⟨Sp.map f⟩

def Scheme.pt.toRingHom (x : (Sp R).pt A) : R →+* A :=
  Sp.pre x.hom

end

variable {X Y : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme

/-- The tautological local point at y, valued in its stalk. -/
def ptOs (X : Scheme.{u}) (y : X) : X.pt (X.Os y) := ⟨X.fromSpecStalk y⟩

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

/-- Support of a point valued in a local ring. -/
def support (x : X.pt A) : X := x.hom (IsLocalRing.closedPoint A)

/-- Evaluation on the stalk. -/
def evalOs (x : X.pt A) : X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom

/-- Evaluation of raw functions. -/
def eval (x : X.pt A) : X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)

end pt
end Scheme

namespace Sp

/-- Raw function on affine space defined by an element of its ring. -/
def raw : R →+* (Sp R).Raw :=
  RingHom.pi fun x => ((Sp R).ptOs x).toRingHom

/-- Global section defined by an element of R, via ΓSpecIso. -/
def global : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv

end Sp

namespace Scheme.Hom

/-- Pull back elements of the affine coordinate ring as raw functions. -/
def spCoord (f : X ⟶ Sp R) : R →+* X.Raw :=
  f.rawMap.comp Sp.raw

end Scheme.Hom

open MvPolynomial

/-- An affine open with a finite system of algebra generators. The coordinates
are raw functions, and regular on the open. The generation clause is phrased
as equality on that open, i.e. genuine equality of sections. -/
structure AChart (f : X ⟶ Sp R) where
  U : X.Opens
  aff : IsAffineOpen U
  I : Type u
  [finite : Fintype I]
  [dec : DecidableEq I]
  z : I → X.Raw
  reg (i : I) : X.RegOn U (z i)
  gen (s : X.Raw) (hs : X.RegOn U s) : ∃ p : MvPolynomial I R,
    ∀ x ∈ U, eval₂ f.spCoord z p x = s x

attribute [instance] AChart.finite AChart.dec

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

/-- Polynomial as a raw function. -/
def eval : MvPolynomial c.I R →+* X.Raw := eval₂Hom f.spCoord c.z

/-- Coordinates on local-ring points. -/
def ev [IsLocalRing A] (x : X.pt A) (i : c.I) : A :=
  x.eval (c.z i)

variable (f : X ⟶ Sp R)
variable {I : Type*} (z : I → X.Raw)

def Gen (V : X.Opens) : Prop :=
  ∀ s : X.Raw, X.RegOn V s → ∃ p : MvPolynomial I R,
    ∀ x ∈ V, eval₂ f.spCoord z p x = s x

end AChart

end AlgebraicGeometry

/-! ## Homogeneous coordinates -/

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

def PSpace (ι : Type) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule ι ℤ)

end AlgebraicGeometry

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace AlgebraicGeometry.PSpace

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι : Type}

local notation "𝒜" => homogeneousSubmodule ι ℤ

/-- The standard open where Xᵢ is nonzero and its section Xⱼ/Xᵢ. -/
def coordinateRatio (i j : ι) : Σ U : (PSpace ι).Opens, Γ(PSpace ι, U) :=
  ⟨Proj.basicOpen 𝒜 (X i), Proj.awayToSection 𝒜 (X i) (HomogeneousLocalization.mk
    ⟨1, ⟨X j, isHomogeneous_X _ _⟩, ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩)⟩

/-- Homogeneous coordinates agree with the standard ratios over every local ring. -/
def HasCoordinates {R : Type} [CommRing R] (x : (PSpace ι).pt R) (v : ι → R) : Prop :=
  Ideal.span (Set.range v) = ⊤ ∧
    ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T) (i j : ι),
      let r := coordinateRatio i j
      ∀ h : ⊤ ≤ (x.map f).hom ⁻¹ᵁ r.1,
        f (v i) * Sp.global.symm ((x.map f).hom.appLE _ _ h r.2) = f (v j)

end AlgebraicGeometry.PSpace

/-! ## Number fields and their finite places -/

namespace OAI.NumberTheory.Transcendence.Arith

variable {K ι : Type*} [Field K] [CharZero K]

/-- Degree of the field generated by the family over ℚ (returns 0 if infinite). -/
def jointDegree (x : ι → K) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

open Classical in
/-- Absolute logarithmic projective height, computed as Mathlib's height over the
field generated by the entries, divided by the degree of that field. The zero family
is assigned height 0. -/
def projectiveHeight (x : ι → K) : ℝ :=
  let F := IntermediateField.adjoin ℚ (Set.range x)
  if h : (Set.range x).Finite ∧ NumberField F then
    letI : NumberField F := h.2
    let y : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    Height.logHeight y / jointDegree x
  else 0

end OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField IsDedekindDomain
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

/-- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

end FinPlace
end OAI.NumberTheory.Transcendence.Arith

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-! ## Line bundles, the canonical class and point fields -/

namespace OAI.NumberTheory.Vojta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

variable {X Y : Scheme.{0}} {k : Type} [Field k]

abbrev sp (R : Type) [CommRing R] := Spec (.of R)
abbrev spMap {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) : sp S ⟶ sp R :=
  Spec.map (CommRingCat.ofHom h)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Closed immersion in some finite projective space over Y. -/
def Projective (π : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift π g)

/-! ### Line bundles -/

/-- Everywhere locally isomorphic to the structure sheaf. -/
def IsLine (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over L U ≅ SheafOfModules.unit _)

abbrev O (x : X) := (X.presheaf.stalk x : Type)
abbrev stalk (L : X.Modules) (x : X) := (L.presheaf.stalk x : Type)
abbrev germ (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : stalk L x :=
  L.presheaf.germ U x hx s

abbrev presheaf (L : X.Modules) :
    PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) := L.val

scoped instance (L : X.Modules) (x : X) : Module (O x) (stalk L x) :=
  inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk (presheaf L).presheaf x))

def Generates (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : Prop :=
  Submodule.span (O x) {germ L s x hx} = ⊤

abbrev pb (f : Y ⟶ X) (L : X.Modules) := (Scheme.Modules.pullback f).obj L

open MonoidalCategory in
def tensor (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (presheaf L ⊗ presheaf M :)

def tensorPow (L : X.Modules) (n : ℕ) : X.Modules :=
  (fun M => tensor M L)^[n] (.unit X.ringCatSheaf)

abbrev globals (π : X ⟶ sp k) (L : X.Modules) : Module k Γ(L, ⊤) :=
  Module.compHom _ (π.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

def dimensionOfSections (π : X ⟶ sp k) (L : X.Modules) :=
  letI := globals π L
  Module.finrank k Γ(L, ⊤)

def Big (π : X ⟶ sp k) (L : X.Modules) : Prop :=
  ∃ d : ℕ, topologicalKrullDim X = d ∧
    ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * dimensionOfSections π (tensorPow L n)

/-! ### Divisors and canonical line -/

attribute [local instance high] ConditionallyCompletePartialOrderSup.toSupSet in
def idealAt (I : X.IdealSheafData) (x : X) : Ideal (O x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.presheaf.germ U x hx).hom

/-- Product of distinct members of a regular system of parameters. -/
def Crossing {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (z : ι → R),
    Function.Injective z ∧
    IsLocalRing.maximalIdeal R = Ideal.span (Set.range z) ∧
    ringKrullDim R = (Nat.card ι : WithBot ℕ∞) ∧
    ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

/-- A line bundle with a section cutting out D. -/
def LineOf (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  IsLine L ∧ ∃ s : Γ(L, ⊤), ∀ x, ∃ e : stalk L x ≃ₗ[O x] O x,
    let a := e (germ L s x trivial)
    idealAt D x = Ideal.span {a} ∧ a ∈ (O x)⁰

/-- Local sections give a stalkwise basis of size n. -/
def IsLocallyFreeOfRank (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M, U),
    ∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin n) (O y) (stalk M y),
      ∀ i, b i = M.presheaf.germ U y hy (s i)

/-- An alternating map of module sheaves. -/
structure Alt (M P : X.Modules) (n : ℕ) where
  app (U : X.Opens) : Γ(M, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(P, U)
  natural {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)) :
    P.presheaf.map i.op (app U v) =
      app V (fun j => M.presheaf.map i.op (v j))

/-- P is exterior power sheaf via universal property. -/
def IsExteriorPower (M P : X.Modules) (n : ℕ) : Prop :=
  ∃ a : Alt M P n, ∀ (N : X.Modules) (b : Alt M N n),
    ∃! h : P ⟶ N, ∀ U v, h.app U (a.app U v) = b.app U v

/-- Kähler differential sheaf via universal property
(Mathlib derivations into module sheaves). -/
def IsKaehlerDifferentialSheaf {S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c,
    ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)

abbrev supp {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : X :=
  x (IsLocalRing.closedPoint R)

abbrev Pt (π : X ⟶ sp k) (F : Type) [Field F] [Algebra k F] :=
  {x : sp F ⟶ X // x ≫ π = spMap (algebraMap k F)}
abbrev AlgPt (π : X ⟶ sp k) := Pt π (AlgebraicClosure k)

section Arithmetic
variable [NumberField k] {π : X ⟶ sp k} {L : X.Modules}

/-- Presents F=k(x) and the point over it. -/
structure FieldOfDefinition (x : AlgPt π) where
  F : IntermediateField k (AlgebraicClosure k)
  num : NumberField F
  finite : Module.Finite k F
  desc : Pt π F
  extends_eq : spMap F.val.toRingHom ≫ desc.val = x.val
  minimal (E : IntermediateField k (AlgebraicClosure k)) (y : Pt π E) :
    spMap E.val.toRingHom ≫ y.val = x.val → F ≤ E

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

end Arithmetic

end OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.Vojta.FixedRank

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical

variable {X Y : Scheme.{0}} {k : Type} [Field k]

/-- Canonical bundle with exterior rank fixed by the Krull dimension. -/
def Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

def IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

def logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

variable {R : Type} [CommRing R] {L : X.Modules}

/-- Section pullback. -/
def pull {U : X.Opens} (f : Y ⟶ X) (s : Γ(L, U)) : Γ(pb f L, f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s

abbrev Fibre (L : X.Modules) (x : sp R ⟶ X) := (Γ(pb x L, ⊤) : Type)

-- Include map by identity for the scalar convention of Mathlib (cf. Modules.Tilde).
scoped instance fibreModule (L : X.Modules) (x : sp R ⟶ X) : Module R (Fibre L x) :=
  Module.compHom _ ((Scheme.ΓSpecIso (.of R)).inv ≫
    (sp R).presheaf.map (𝟙 ⊤).op).hom

/-- Section value. -/
def value {U : X.Opens} (s : Γ(L, U)) (x : sp R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) : Fibre L x :=
  (pb x L).presheaf.map (homOfLE h).op (pull x s)

end OAI.NumberTheory.Vojta.FixedRank

namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}}

abbrev countingBase (S : Finset (FinPlace K)) := Set.integer (S : Set (FinPlace K)) K

/-- Data of an arbitrary proper model used in defining the counting function.
No flatness assumptions. -/
structure ReductionModel (π : X ⟶ Sp K) where
  S : Finset (FinPlace K)
  Y : Scheme.{0}
  model : Y ⟶ Sp (countingBase S)
  proper : IsProper model
  j : X ⟶ Y
  pb : IsPullback j π model (Sp.map (countingBase S).val.toRingHom)

end OAI.NumberTheory.Vojta.Geometry

/-! ## Finite codes and their interpretation -/

namespace OAI.NumberTheory.Transcendence.Effective

open scoped Classical

/-- Numerator and denominator. A zero denominator gives zero. -/
abbrev RatCode := ℤ × ℕ

def decodeRat (z : RatCode) : ℚ := z.1 / (z.2 : ℚ)

open Polynomial in
def decodeCoeff (l : List RatCode) : Polynomial ℚ :=
  l.foldr (fun z p => C (decodeRat z) + X * p) 0

/-- Sum of terms. Each term gives a list of variable indices (repeat for powers)
and a coefficient code. A variable index out of range is interpreted as zero
(i.e., that term drops out). -/
abbrev PolyCode (α : Type) := List (List ℕ × α)

open MvPolynomial in
def decodePoly {α : Type} {R : Type*} [CommSemiring R] (dec : α → R) (n : ℕ)
    (l : PolyCode α) : MvPolynomial (Fin n) R :=
  (l.map fun p => C (dec p.2) *
    (p.1.map fun i => if h : i < n then X (⟨i, h⟩ : Fin n) else 0).prod).sum

end OAI.NumberTheory.Transcendence.Effective

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

/-- Numerator and denominator. A zero denominator gives zero. -/
abbrev RatCode := ℤ × ℕ

def RatCode.val (q : RatCode) : ℚ :=
  OAI.NumberTheory.Transcendence.Effective.decodeRat q

/-- Rational coefficients in ascending order of degree. -/
abbrev Coeff := List RatCode

def Coeff.val (q : Coeff) : Polynomial ℚ :=
  OAI.NumberTheory.Transcendence.Effective.decodeCoeff q

/-- Evaluate as polynomial (intended at the image of the chosen primitive element). -/
def Coeff.eval (q : Coeff) (β : F) : F :=
  q.foldr (fun r y => r.1 / (r.2 : F) + β * y) 0

def Coeff.Represents (q : Coeff) [CharZero K] (α : K) : Prop :=
  q.val = minpoly ℚ α ∧ IntermediateField.adjoin ℚ {α} = ⊤

/-- Each term has a list of zero-based variable indices followed by a coefficient.
Repeated indices express powers. A missing variable gives zero. -/
abbrev Poly := List (List ℕ × Coeff)

def Poly.val (p : Poly) (α : K) (n : ℕ) : MvPolynomial (Fin n) K :=
  OAI.NumberTheory.Transcendence.Effective.decodePoly (Coeff.eval · α) n p

def Poly.eval (p : Poly) (β : F) (xs : List F) : F :=
  (p.map fun z => z.2.eval β * (z.1.map (fun i => xs[i]?.getD 0)).prod).sum

/-- A clause gives the number of auxiliary variables, the equations, the
inequations and the output polynomials. Auxiliary variables follow the inputs. -/
abbrev Clause := ℕ × List Poly × List Poly × List Poly

def Clause.eval (c : Clause) (β : F) (xs : List F) : Set (List F) :=
  {zs | ∃ ys : List F, ys.length = c.1 ∧
    (∀ p ∈ c.2.1, p.eval β (xs ++ ys) = 0) ∧
    (∀ p ∈ c.2.2.1, p.eval β (xs ++ ys) ≠ 0) ∧
    zs = c.2.2.2.map (Poly.eval · β (xs ++ ys))}

/-- Finite union of clauses. -/
abbrev Recipe := List Clause

def Recipe.eval (r : Recipe) (β : F) (xs : List F) : Set (List F) :=
  {zs | ∃ c ∈ r, zs ∈ c.eval β xs}

end OAI.NumberTheory.EffectiveVojta

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{0}} {R : Type} [CommRing R]

/-- Affine patch with coordinates. -/
structure Patch (π : X ⟶ Sp R) where
  U : X.Opens
  aff : IsAffineOpen U
  n : ℕ
  z : Fin n → X.Raw
  reg (i : Fin n) : X.RegOn U (z i)
  gen : AChart.Gen π z U

namespace Patch
variable {π : X ⟶ Sp R} (P : Patch π)

abbrev chart : AChart π where
  U := P.U
  aff := P.aff
  I := Fin P.n
  z := P.z
  reg := P.reg
  gen := P.gen

abbrev eval : MvPolynomial (Fin P.n) R →+* X.Raw := P.chart.eval

variable {A : Type} [CommRing A] [IsLocalRing A]

abbrev ev (x : X.pt A) : Fin P.n → A := P.chart.ev x

/-- Usual coordinates for points with support in the patch. -/
def coord (x : X.pt A) : List A := List.ofFn (P.ev x)

end Patch

variable {K : Type} [Field K] {π : X ⟶ Sp K}

/-- Arity and equations for a patch. -/
abbrev EqPatch := ℕ × List Poly

/-- Solution predicate on coordinate tuples. -/
def EqPatch.Holds (q : EqPatch) {F : Type} [Field F] (β : F) (xs : List F) : Prop :=
  xs.length = q.1 ∧ ∀ p ∈ q.2, Poly.eval p β xs = 0

attribute [local instance high] Field.instIsLocalRing in

/-- Over each field extension, the solutions are exactly the tuples of
coordinates of points in this patch. -/
def EqPatch.Encodes (q : EqPatch) (α : K) (P : Patch π) : Prop :=
  q.1 = P.n ∧ ∀ {F : Type} [Field F] [Algebra K F] (xs : List F),
    q.Holds (algebraMap K F α) xs ↔
    ∃ x : X.pt F, π.pt x = Sp.pt (algebraMap K F) ∧ x.support ∈ P.U ∧ P.coord x = xs

/-- Complement of the output exceptional set (where the one output equation
is false, i.e. the specified polynomial doesn't vanish, in the patch). -/
def Patch.outside (P : Patch π) (α : K) (p : Poly) : X.Opens :=
  P.U ⊓ X.unitOpen (P.eval (p.val α P.n))

end OAI.NumberTheory.EffectiveVojta

/-! ## Section heights -/

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

open scoped OAI.NumberTheory.Vojta.FixedRank

/-- A line bundle equipped with a finite list of generating global sections.
At each point at least one germ spans, equivalently the germs jointly span
(since the stalk is rank one free over a local ring). -/
structure Generator (Y : Scheme.{0}) where
  L : Y.Modules
  line : IsLine L
  n : ℕ
  s : Fin n → Γ(L, ⊤)
  gen (y : Y) : ∃ i, Generates L (s i) y trivial

variable {Y : Scheme.{0}}

/-- Presentation of a line bundle as a difference pos - neg of generated
ones (additive notation). -/
structure Presentation (L : Y.Modules) where
  pos : Generator Y
  neg : Generator Y
  presents : Nonempty (tensor L neg.L ≅ pos.L)

section
variable (G : Generator Y) {R : Type} [CommRing R] (y : Y.pt R)

/-- Values of the generating sections in a fibre basis. -/
def Generator.values (e : FixedRank.Fibre G.L y.hom ≃ₗ[R] R) : Fin G.n → R :=
  fun i => e (FixedRank.value (G.s i) y.hom le_rfl)

/-- The allowed lists of coordinates. -/
def Generator.valueLists : Set (List R) :=
  {vs | ∃ e, vs = List.ofFn (G.values y e)}

end

variable {F : Type} [Field F] [CharZero F]

/-- Absolute logarithmic projective height of a list of algebraic numbers. -/
def coordHeight (vs : List F) : ℝ :=
  OAI.NumberTheory.Transcendence.Arith.projectiveHeight vs.get

attribute [local instance high] EuclideanDomain.toNontrivial in
/-- Absolute logarithmic projective height, using a choice of coordinates.
For algebraic fields only. -/
def Generator.height (G : Generator Y) (y : Y.pt F) : ℝ :=
  coordHeight (Classical.epsilon (· ∈ G.valueLists y))

/-- Presented height, for algebraic fields. -/
def Presentation.height {L : Y.Modules} (P : Presentation L) (y : Y.pt F) : ℝ :=
  P.pos.height y - P.neg.height y

end OAI.NumberTheory.EffectiveVojta

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory

/-- Height code on one patch of the input. -/
abbrev HeightCode := Recipe × Recipe

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}

attribute [local instance 1500] Field.instIsLocalRing Semifield.toCommSemiring in
attribute [local instance 2000] ValuationRing.isLocalRing in
/-- Geometric meaning of a recipe on a patch of X. -/
def Generator.Realizes (G : Generator Y)
    (f : Y ⟶ X) (a : Patch π) (α : K) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] [Algebra K F] (y : Y.pt F),
    π.pt (f.pt y) = Sp.pt (algebraMap K F) → (f.pt y).support ∈ a.U →
      let vs := r.eval (algebraMap K F α) (a.coord (f.pt y))
      vs.Nonempty ∧ vs ⊆ G.valueLists y

/-- Geometric meaning of the height presentation data. -/
def Presentation.Realizes {L : Y.Modules} (P : Presentation L)
    (f : Y ⟶ X) (a : Patch π) (α : K) (c : HeightCode) : Prop :=
  P.pos.Realizes f a α c.1 ∧ P.neg.Realizes f a α c.2

end OAI.NumberTheory.EffectiveVojta

/-! ## Truncated counting at finite places -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- A specified embedding in projective space over `K`, with the
variables numbered 0 through `n-1`. The underlying
`PSpace` over ℤ and product convention match
`OAI.NumberTheory.Vojta.Projective`.
-/
structure ProjectiveEmbedding (π : X ⟶ Sp K) where
  ι : Type
  n : ℕ
  index : Fin n ≃ ι
  j : X ⟶ PSpace ι
  closed : IsClosedImmersion (prod.lift π j)

namespace HomogContact

variable {F : Type} [Field F] {ι : Type}

section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- Locally primitive vector. -/
def Primitive (v : Valuation F Γ) (u : ι → F) : Prop :=
  (∀ i, v (u i) ≤ 1) ∧ ∃ i, v (u i) = 1

/-- `a` scales `p` (mapped to `F`) to a locally primitive equation. -/
def PrimitiveScale (v : Valuation F Γ) (r : K →+* F)
    (p : MvPolynomial ι K) (a : F) : Prop :=
  Primitive v (fun m => a * r (p.coeff m))

end

end HomogContact

end OAI.NumberTheory.EffectiveVojta

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.NumberTheory.EffectiveVojta

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

/-- The finite data used for contact. -/
abbrev ContactCode := List Coeff × Bool × List (Recipe × List Poly)

namespace ContactCode

def guards (C : ContactCode) : List Coeff := C.1
def projective (C : ContactCode) : Bool := C.2.1
def charts (C : ContactCode) : List (Recipe × List Poly) := C.2.2

end ContactCode

/-- Model with closed target.
Inherits the finite set `S` of excluded finite places. -/
structure ModelContact (π : X ⟶ Sp k) (D : Set X)
    extends OAI.NumberTheory.Vojta.Geometry.ReductionModel π where
  target : Set Y
  closed : IsClosed target
  preimage : j ⁻¹' target = D

namespace ModelContact

/-- Nonexcluded contact. The existence test for a lift uses the
valuation subring (localization at w). -/
def hit (m : ModelContact π D)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : FinPlace F) : Prop :=
  w.comap (π.pt x).toRingHom ∉ m.S ∧
  ∃ y : m.Y.pt (w.valuation F).valuationSubring,
    y.map (w.valuation F).valuationSubring.subtype = m.j.pt x ∧ y.support ∈ m.target

/-- A list of polynomials over the model base, in coordinates of a chart,
cuts out the target support there. (`b` vanishes at `y` iff its germ is
not a unit.) -/
def Equations (m : ModelContact π D) (q : Patch m.model)
    (B : List (MvPolynomial (Fin q.n) (OAI.NumberTheory.Vojta.Geometry.countingBase m.S))) : Prop :=
  ∀ y ∈ q.U, (y ∈ m.target ↔ ∀ b ∈ B, ¬ IsUnit (q.eval b y))

attribute [local instance 1500] Field.instIsLocalRing Semifield.toCommSemiring in
attribute [local instance 2000] ValuationRing.isLocalRing in
/-- The recipe describes on field points exactly the graph
from `p` to the (generic fibre of the) model chart `q`. -/
def Graph (m : ModelContact π D) (α : k) (p : Patch π) (q : Patch m.model)
    (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ p.U →
    ∀ ys : List F,
      (ys ∈ r.eval ((π.pt x).toRingHom α) (p.coord x) ↔
        (m.j.pt x).support ∈ q.U ∧ ys = q.coord (m.j.pt x))

/-- A piece represents the graph and equations on a model chart. -/
def ChartAt (m : ModelContact π D) (α : k) (p : Patch π) (q : Patch m.model)
    (piece : Recipe × List Poly) : Prop :=
  m.Graph α p q piece.1 ∧
  ∃ B, m.Equations q B ∧
    piece.2.map (fun b => b.val α q.n) =
    B.map (MvPolynomial.map (OAI.NumberTheory.Vojta.Geometry.countingBase m.S).val.toRingHom)

end ModelContact

end OAI.NumberTheory.EffectiveVojta

namespace OAI.NumberTheory.EffectiveVojta

/-- The patch records the log-canonical height, the big-bundle height and the
truncated count, in that order. -/
abbrev Packet := HeightCode × HeightCode × ContactCode

/-- The input gives the minimal polynomial of a primitive element, a list of
patch equations and their associated data, a degree bound and a tolerance.
Field coefficients in both input and output refer to this primitive element. -/
abbrev Input := (Coeff × List (EqPatch × Packet)) × (ℕ × RatCode)

/-- Output describing the exceptional set. Patch index (zero-based) and polynomial
on the patch. Include in the exception everything off the patch. -/
abbrev Cut := ℕ × Poly

end OAI.NumberTheory.EffectiveVojta

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

namespace ProjectiveEmbedding

variable (e : ProjectiveEmbedding π)

/-- Homogeneous coordinates via the standard basic opens and coordinate ratios. -/
def HasCoordinates {R : Type} [CommRing R] (x : X.pt R) (u : Fin e.n → R) : Prop :=
  PSpace.HasCoordinates (e.j.pt x) (u ∘ e.index.symm)

/-- The equations are homogeneous and cut out `D` as a **set**
in `X`. Tested on field-valued points (equivalently on residue
fields), using the structure hom to evaluate coefficients. -/
def CutsOut (D : Set X) (B : List (MvPolynomial (Fin e.n) K)) : Prop :=
  (∀ p ∈ B, ∃ d, p.IsHomogeneous d) ∧
    ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F), e.HasCoordinates x u →
      (x.support ∈ D ↔ ∀ p ∈ B, p.eval₂ (π.pt x).toRingHom u = 0)

/-- The contact embedding is given on a patch by coordinate laws,
i.e., a recipe returning representatives. This permits any ordinary
local formulas such as tuples of polynomials on a principal
open, covering the patch. Tested on field-valued points. -/
def HasCode (α : K) (P : Patch π) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ P.U →
    let outputs := r.eval ((π.pt x).toRingHom α) (P.coord x)
    outputs.Nonempty ∧ ∀ ys ∈ outputs, ∃ u, e.HasCoordinates x u ∧ List.ofFn u = ys

end ProjectiveEmbedding

variable [NumberField K]

/-- Each excluded place has a nonzero guard which fails to be a local unit. -/
def ContactCode.Excludes (C : ContactCode) (α : K) (S : Finset (FinPlace K)) : Prop :=
  ∀ v ∈ S, ∃ g ∈ C.guards, g.eval α ≠ 0 ∧ v.valuation K (g.eval α) ≠ 1

/-- The charts and equations cover the model and describe the target on each chart. -/
def ModelContact.HasCode (m : ModelContact π D) (α : K) (p : Patch π)
    (C : ContactCode) : Prop :=
  C.projective = false ∧ C.Excludes α m.S ∧
    (∀ piece ∈ C.charts, ∃ q, m.ChartAt α p q piece) ∧
    ∀ y : m.Y, ∃ piece ∈ C.charts, ∃ q, m.ChartAt α p q piece ∧ y ∈ q.U

namespace Solvers

/-- The geometric inputs for the homogeneous test. -/
structure Homogeneous (π : X ⟶ Sp K) (D : Set X) where
  S : Finset (FinPlace K)
  embedding : ProjectiveEmbedding π
  equations : List (MvPolynomial (Fin embedding.n) K)
  cuts : embedding.CutsOut D equations

/-- The code records guards for the excluded places, the coordinate
laws and the equations. -/
def Homogeneous.HasCode (c : Homogeneous π D)
    (α : K) (P : Patch π) (C : ContactCode) : Prop :=
  C.Excludes α c.S ∧ C.projective = true ∧
  ∃ (r : Recipe) (B : List Poly),
    C.charts = [(r, B)] ∧
    c.embedding.HasCode α P r ∧
    B.map (fun p => p.val α c.embedding.n) = c.equations

variable {F : Type} [Field F] [NumberField F]

open HomogContact (Primitive PrimitiveScale)

/-- Outside the excluded places every nonzero equation vanishes on reduction.
Point coordinates and each equation are independently scaled to be primitive. -/
def Homogeneous.hit (c : Homogeneous π D) (x : X.pt F) (w : FinPlace F) : Prop :=
  let r := (π.pt x).toRingHom
  let v := w.valuation F
  w.comap r ∉ c.S ∧ ∃ u, c.embedding.HasCoordinates x u ∧ Primitive v u ∧
    ∀ p ∈ c.equations, p ≠ 0 → ∃ a, PrimitiveScale v r p a ∧ v (a * p.eval₂ r u) < 1

/-- Contact specification. -/
def Contact (π : X ⟶ Sp K) (D : Set X) :=
  ModelContact π D ⊕ Homogeneous π D

namespace Contact

/-- Contact presentation, using the given primitive element α and patch p. -/
def Presented (t : Contact π D) (α : K) (p : Patch π) (C : ContactCode) : Prop :=
  Sum.elim (fun m => m.HasCode α p C) (fun m => m.HasCode α p C) t

/-- Contact outside the exclusions. The structure map determines the base field embedding. -/
def hit (t : Contact π D) (x : X.pt F) (w : FinPlace F) : Prop :=
  Sum.elim (fun m => m.hit x w) (fun m => m.hit x w) t

open scoped Classical in
/-- Truncated counting function, absolutely normalized.
Each place contributes at most once, with weight
log #κ(w) / [F:ℚ]. -/
def count (t : Contact π D) (x : X.pt F) : ℝ :=
  (∑ᶠ w : FinPlace F, if t.hit x w then Real.log w.asIdeal.absNorm else 0) /
    Module.finrank ℚ F

end Contact

end Solvers
end OAI.NumberTheory.EffectiveVojta

namespace OAI.NumberTheory.EffectiveVojta.Solvers

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

/-- The mathematical problem represented by the input. `X` is the variety,
`f : Y ⟶ X` the projective modification, `D` the divisor. Use one or more
affine patches of `X` in the isomorphism locus, of which at least one is nonempty.
(In the purely projective case take `f` the identity and for example any finite
affine open cover of `X`.) -/
structure Problem where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  X : Scheme.{0}
  π : X ⟶ sp K
  proper : IsProper π
  smooth : Smooth π
  integral : IsIntegral X

  D : X.IdealSheafData
  /-- The divisor has normal crossings étale locally. -/
  nc : ∀ x, ∃ (U : Scheme.{0}) (p : U ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)
  err : X.Modules
  line : IsLine err
  big : Big π err

  Y : Scheme.{0}
  f : Y ⟶ X
  integralY : IsIntegral Y
  projective : OAI.NumberTheory.Vojta.Projective (f ≫ π)

  patches : List (Patch π)
  iso_over : ∀ p ∈ patches, IsIso (f ∣_ p.U)
  nonempty : ∃ p ∈ patches, (p.U : Set X).Nonempty

  hKD : Presentation (pb f (FixedRank.logCanonicalBundle π D))
  hA : Presentation (pb f err)
  contact : Contact π D.support

  b : ℕ
  ε : ℚ
  degree_pos : 1 ≤ b
  eps_pos : 0 < ε

attribute [instance] Problem.field Problem.nf

/-- The two patch lists have equal length and agree at each index. All codes
use the primitive element α. -/
def Problem.Encoded (P : Problem) (α : P.K) (u : Input) : Prop :=
  u.1.1.Represents α ∧
  u.2.1 = P.b ∧
  u.2.2.val = P.ε ∧
  List.Forall₂ (fun patch (item : EqPatch × Packet) =>
    item.1.Encodes α patch ∧
    P.hKD.Realizes P.f patch α item.2.1 ∧
    P.hA.Realizes P.f patch α item.2.2.1 ∧
    P.contact.Presented α patch item.2.2.2) P.patches u.1.2

/-- The exceptional set contains the complement of the patch and the zero
locus of the given equation in the patch. -/
def Problem.exception (P : Problem) (α : P.K) (patch : Patch P.π) (p : Poly) : Set P.X :=
  (patch.outside α p : Set P.X)ᶜ

attribute [local instance] FieldOfDefinition.num

/-- For each eligible point, evaluate the section heights at its unique lift
and the truncated count and discriminant in its field of definition. -/
def Problem.Correct (P : Problem) (Z : Set P.X) (C : ℤ) : Prop :=
  ∀ (x : AlgPt P.π), supp x.val ∉ Z → supp x.val ∉ P.D.support →
  ∀ (F : FieldOfDefinition x), Module.finrank P.K F.F ≤ P.b →
    (∃! y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val) ∧
    ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val →
      P.hKD.height y ≤
        P.contact.count ⟨F.desc.val⟩ + normalizedLogDiscriminant F.F + (P.ε : ℝ) * P.hA.height y + C

/-- The cut is valid (patch index resolves, exceptional set is proper closed)
and correct with the given integer. -/
def Problem.Solved (P : Problem) (α : P.K) (e : Cut) (C : ℤ) : Prop :=
  ∃ p : Patch P.π, P.patches[e.1]? = some p ∧
    let Z := P.exception α p e.2
    IsClosed Z ∧ Z ≠ Set.univ ∧ P.Correct Z C

end OAI.NumberTheory.EffectiveVojta.Solvers

/-! ## Coverage and uniform solvers -/

namespace OAI.NumberTheory.EffectiveVojta.Solvers

/-- Every geometric problem admits a finite encoding. -/
theorem coverage (P : Problem) : ∃ α u, P.Encoded α u := by
  sorry

-- The standard Primcodable instance on Input is large (nested products/lists).
set_option synthInstance.maxSize 1000

/-- Compute a proper exceptional set and a positive integer constant. -/
theorem solve_correct :
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C := by
  sorry

/-- In positive dimension, compute a proper exceptional set for any given integer constant. -/
theorem prescribed_correct :
  ∃ f : Input × ℤ →. Cut, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X →
      ∀ C : ℤ, ∃ e ∈ f (u, C), P.Solved α e C := by
  sorry

end OAI.NumberTheory.EffectiveVojta.Solvers
