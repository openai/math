module

public import Mathlib

@[expose] public noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace OAI.NumberTheory.Vojta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors

variable {X Y : Scheme.{0}} {k : Type} [Field k]

abbrev sp (R : Type) [CommRing R] := Spec (.of R)
abbrev spMap {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) : sp S ⟶ sp R :=
  Spec.map (CommRingCat.ofHom h)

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

-- The next definition supplies the stalk local ring proof reused by `HasNormalCrossings`.
def HasSimpleNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, Crossing (idealAt D x)

/-- Geometric normal crossings are crossings étale locally. -/
def HasNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)

/-- A line with a section cutting out D. -/
def LineOf (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  IsLine L ∧ ∃ s : Γ(L, ⊤), ∀ x, ∃ e : stalk L x ≃ₗ[O x] O x,
    let a := e (germ L s x trivial)
    idealAt D x = Ideal.span {a} ∧ a ∈ (O x)⁰

/-- Local sections forming bases of rank n at each stalk. -/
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

def Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules),
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

def IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

def logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

/-! ### Heights and counts -/

abbrev supp {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : X :=
  x (IsLocalRing.closedPoint R)

abbrev Pt (π : X ⟶ sp k) (F : Type) [Field F] [Algebra k F] :=
  {x : sp F ⟶ X // x ≫ π = spMap (algebraMap k F)}
abbrev AlgPt (π : X ⟶ sp k) := Pt π (AlgebraicClosure k)

section Arithmetic
variable [NumberField k] {π : X ⟶ sp k} {L : X.Modules}

/-- The least field of definition and the point over it. -/
structure FieldOfDefinition (x : AlgPt π) where
  F : IntermediateField k (AlgebraicClosure k)
  num : NumberField F
  finite : Module.Finite k F
  desc : Pt π F
  extends_eq : spMap F.val.toRingHom ≫ desc.val = x.val
  minimal (E : IntermediateField k (AlgebraicClosure k)) (y : Pt π E) :
    spMap E.val.toRingHom ≫ y.val = x.val → F ≤ E

attribute [local instance] FieldOfDefinition.num

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

abbrev Primes (F : Type) [Field F] [NumberField F] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 F)

abbrev integers (S : Finset (Primes k)) := Set.integer (S : Set (Primes k)) k

structure CountingModel (π : X ⟶ sp k) where
  S₀ : Finset (Primes k) -- infinite places implicit
  Y : Scheme.{0}
  model : Y ⟶ sp (integers S₀)
  proper : IsProper model
  j : X ⟶ Y
  genericFibre : IsPullback j π model (spMap (integers S₀).val.toRingHom)

variable {F : Type} [Field F] [NumberField F] [Algebra k F]

def Good (M : CountingModel π) (w : Primes F) : Prop :=
  ∀ v ∈ M.S₀, w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 F)) ≠ v.asIdeal

abbrev dvr (w : Primes F) := (w.valuation F).valuationSubring

def Hit (M : CountingModel π) (D : Set X) (x : Pt π F) (w : Primes F) : Prop :=
  Good M w ∧ ∃ y : sp (dvr w) ⟶ M.Y,
    spMap (dvr w).subtype ≫ y = x.val ≫ M.j ∧ supp y ∈ closure (M.j '' D)

def logAbsoluteNorm (w : Primes F) := Real.log w.asIdeal.absNorm

def count (M : CountingModel π) (D : Set X) (x : Pt π F) : ℝ :=
  (∑ᶠ w, if Hit M D x w then logAbsoluteNorm w else 0) / Module.finrank ℚ F

structure Model (π : X ⟶ sp k) (L : X.Modules) where
  Y : Scheme.{0}
  base : Y ⟶ sp (𝓞 k)
  proper : IsProper base
  j : X ⟶ Y
  genericFibre : IsPullback j π base (spMap (algebraMap (𝓞 k) k))
  ext : Y.Modules
  line : IsLine ext
  ident : pb j ext ≅ L

/-- Use arbitrary bases at stalks, hence also in fibres. -/
abbrev StalkCoordinates (L : X.Modules) := ∀ x, stalk L x ≃ₗ[O x] O x

/-- Value of a section. -/
def value {E : Type} [CommRing E] [IsLocalRing E] (b : StalkCoordinates L) {U : X.Opens}
    (s : Γ(L, U)) (x : sp E ⟶ X) (hx : supp x ∈ U) : E :=
  Scheme.stalkClosedPointTo x (b _ (germ L s _ hx))

attribute [local instance high] NormedField.toNormedCommRing ValuationRing.isLocalRing in
/-- A continuous Hermitian metric at infinity. Scale is norm of the basis vector.
Continuity means continuity of the norm in local frames in the usual topology
(on affines: pointwise convergence on the ring). -/
structure Hermitian (π : X ⟶ sp k) (b : StalkCoordinates L) where
  scale : (sp ℂ ⟶ X) → ℝ
  pos : ∀ x, 0 < scale x
  conj : ∀ x, scale (spMap (starRingEnd ℂ) ≫ x) = scale x
  continuous (U : X.Opens) (s : Γ(L, U)) (frame : ∀ x hx, Generates L s x hx)
      (R : Type) [CommRing R] (i : sp R ⟶ X) [IsOpenImmersion i] (hi : ∀ y, i y ∈ U)
      (σ : sp ℂ ⟶ sp k) :
    letI : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
    ContinuousOn (fun p : R →+* ℂ =>
      let x := spMap p ≫ i
      scale x * ‖value b s x (hi _)‖) {p | (spMap p ≫ i) ≫ π = σ}

abbrev Kv (w : Primes F) := w.adicCompletion F
abbrev valV (w : Primes F) : Valuation (Kv w) (WithZero (Multiplicative ℤ)) := Valued.v
abbrev Ov (w : Primes F) := (valV w).valuationSubring

def restrictSection (m : Model π L) {U : m.Y.Opens} (s : Γ(m.ext, U)) :
    Γ(L, m.j ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction m.j).homEquiv _ _ m.ident.hom).app U s

def Extends (m : Model π L) (x : Pt π F) (w : Primes F) (y : sp (Ov w) ⟶ m.Y) : Prop :=
  spMap (Ov w).subtype ≫ y = spMap (algebraMap F (Kv w)) ≫ x.val ≫ m.j

attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial ValuationSubring.isLocalRing in
/-- Order of a nonzero fibre vector in the model lattice: for any local
frame at the reduction (its value generates the lattice), the vector divided
by that value has the given order. Valuation multiplicative, exp(−1)
on a uniformizer. -/
def IsOrder (m : Model π L) (b : StalkCoordinates L) (x : Pt π F)
    (w : Primes F) (a : F) (n : ℤ) : Prop :=
  ∀ y, Extends m x w y →
    ∀ (U : m.Y.Opens) (_ : supp y ∈ U) (s : Γ(m.ext, U))
      (_ : ∀ z hz, Generates m.ext s z hz),
    ∃ hx, valV w (algebraMap F (Kv w) (a / value b (restrictSection m s) x.val hx)) =
      WithZero.exp (-n)

def ord (m : Model π L) (b : StalkCoordinates L) (x : Pt π F) (w : Primes F) (a : F) :=
  Classical.epsilon (IsOrder m b x w a)

def formula (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (x : Pt π F) (a : F) : ℝ :=
  ((∑ᶠ w, logAbsoluteNorm w * ord m b x w a) -
    (∑ w : InfinitePlace F, w.mult *
      Real.log (H.scale (spMap w.embedding ≫ x.val) * ‖w.embedding a‖))) /
    Module.finrank ℚ F

/-- Absolute logarithmic Weil height, up to bounded error. -/
def Weil (L : X.Modules) (h : AlgPt π → ℝ) : Prop :=
  ∃ (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (C : ℝ),
    ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |h x - formula m b H P.desc 1| ≤ C

end Arithmetic

end OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.Vojta.Unbounded

-- The solution defines `charge` in a separate module with a fresh auxiliary proof cache.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open NumberField IsDedekindDomain

/-- Base-field cost Bᵤ(F). -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification T(E/F). -/
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

open AlgebraicGeometry CategoryTheory

attribute [local instance high] EuclideanDomain.toNontrivial ValuationRing.isLocalRing

/-- FK(P), inside E. -/
def pointField {X : Scheme.{0}} {E : Type} [Field E]
    (F : Type) [Field F] [Algebra F E] (P : sp E ⟶ X) : IntermediateField F E :=
  IntermediateField.adjoin F (Set.range
    (Scheme.descResidueField (Scheme.stalkClosedPointTo P)).hom)

/-- Truncated height inequality over a varying base. -/
theorem relative_truncated_height_inequality :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (L : X.Modules) (_ : IsLine L) (_ : Big π L)
    (M : CountingModel π) (b : ℕ) (_ : 1 ≤ b) (η : ℝ) (_ : 0 < η),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (hKD hL : AlgPt π → ℝ), Weil (logCanonicalBundle π D) hKD → Weil L hL →
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
            [Algebra F E] [Algebra K E]
            (P : Pt π E) (σ : E →ₐ[K] AlgebraicClosure K)
            (x : AlgPt π) (_ : x.val = spMap σ.toRingHom ≫ P.val),
            supp P.val ∉ Z → Module.finrank F (pointField F P.val) ≤ b →
            hKD x ≤ count M D.support P + charge F E + η * hL x + C * cost u F := by
  sorry

end OAI.NumberTheory.Vojta.Unbounded
