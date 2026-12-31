module

public import Mathlib

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

-- Use the category structure directly for morphisms of spaces.
attribute [-instance] ReflQuiver.toQuiver

variable {k : Type} [CommRing k]

variable (k) in
/-- A functor from commutative `k`-algebras to `Type`. Writing `X A` for the
type of `A`-points of `X`, the structure maps are `X.map φ : X A → X B` for
`φ : A ⟶ B` (morphism in `CommAlgCat k`). No sheaf condition imposed here. -/
structure Space where
  /-- Points -/
  obj : CommAlgCat.{0} k → Type
  /-- Map on points -/
  map {A B} (φ : A ⟶ B) : obj A → obj B
  map_id {A} (x : obj A) : map (𝟙 _) x = x
  map_comp {A B C} (φ : A ⟶ B) (ψ : B ⟶ C) (x : obj A) :
    map (φ ≫ ψ) x = map ψ (map φ x)

namespace Space

attribute [simp] map_id map_comp

instance : CoeFun (Space k) (fun _ => CommAlgCat k → Type) := ⟨Space.obj⟩

/-- A morphism of spaces `f : X ⟶ Y`. The map on points is `f.app x`. -/
structure Hom (X Y : Space k) where
  /-- Map on points -/
  app {A} : X A → Y A
  naturality {A B} (φ : A ⟶ B) (x : X A) : app (X.map φ x) = Y.map φ (app x)

attribute [simp] Hom.naturality

instance : Category (Space k) where
  Hom := Hom
  id _ := ⟨fun x => x, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.app (f.app x), by
    intro _ _ φ x
    rw [f.naturality, g.naturality]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {X Y Z : Space k} {A B : CommAlgCat.{0} k}

end Space

variable {A B C : CommAlgCat.{0} k}

/-- The functor of points of the spectrum of a ring `A`. -/
def Spec (A : CommAlgCat.{0} k) : Space k where
  obj B := A ⟶ B
  map f x := x ≫ f
  map_id := Category.comp_id
  map_comp f g x := (Category.assoc x f g).symm

/-- Morphism on spectra induced by a ring homomorphism. -/
def Spec.map (φ : A ⟶ B) : Spec B ⟶ Spec A where
  app x := φ ≫ x
  naturality ψ x := (Category.assoc φ x ψ).symm

namespace Space

variable {X Y Z : Space k}

/-- Morphism corresponding to an `A`-point. -/
def ofPoint (x : X A) : Spec A ⟶ X where
  app ψ := X.map ψ x
  naturality φ ψ := X.map_comp ψ φ x

def pb (f : X ⟶ Z) (g : Y ⟶ Z) : Space k where
  obj A := {p : X A × Y A // f.app p.1 = g.app p.2}
  map φ p := ⟨(X.map φ p.val.1, Y.map φ p.val.2), by simp [p.property]⟩
  map_id _ := by simp
  map_comp _ _ _ := by simp

def pb.snd (f : X ⟶ Z) (g : Y ⟶ Z) : pb f g ⟶ Y where
  app p := p.val.2
  naturality _ _ := rfl

end Space

def primeMap (φ : A ⟶ B) : PrimeSpectrum B → PrimeSpectrum A :=
  PrimeSpectrum.comap φ.hom.toRingHom

namespace Space

variable {X Y Z : Space k}

/-- Representative for a point. -/
structure PointRep (X : Space k) where
  A : CommAlgCat.{0} k
  x : X A
  p : PrimeSpectrum A

def PointRep.Rel (a b : PointRep X) : Prop :=
  ∃ φ : a.A ⟶ b.A, X.map φ a.x = b.x ∧ primeMap φ b.p = a.p

/-- Underlying topological space. -/
def Pt (X : Space k) : Type 1 :=
  Quot (PointRep.Rel (X := X))

/-- The continuous map from `PrimeSpectrum A` induced by an `A`-point. -/
def point (x : X A) (p : PrimeSpectrum A) : X.Pt :=
  Quot.mk _ ⟨A, x, p⟩

variable {T : Type*}

/-- Define a map on points by defining it on representatives. -/
def Pt.lift (F : ∀ {A} (_ : X A), PrimeSpectrum A → T)
    (naturality : ∀ {A B} (φ : A ⟶ B) (x : X A) p,
      F (X.map φ x) p = F x (primeMap φ p)) :
    X.Pt → T :=
  Quot.lift (fun a : PointRep X => F a.x a.p) (by
    rintro a b ⟨φ, hφ, e⟩
    rw [← hφ, naturality, e])

/-- The final topology with respect to the family of maps `point x`. -/
instance : TopologicalSpace X.Pt where
  IsOpen S := ∀ ⦃A⦄ (x : X A), IsOpen (point x ⁻¹' S)
  isOpen_univ := fun _ _ => isOpen_univ
  isOpen_inter _ _ h h' _ x := (h x).inter (h' x)
  isOpen_sUnion S h A x := by
    rw [Set.sUnion_eq_biUnion, Set.preimage_iUnion]
    exact isOpen_iUnion fun s => by
      rw [Set.preimage_iUnion]
      exact isOpen_iUnion fun hs => h s hs x

end Space
section

structure Subsp (X : Space k) where
  /-- Membership -/
  mem {A : CommAlgCat.{0} k} : X A → Prop
  map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) {x} : mem x → mem (X.map φ x)

namespace Subsp

variable {X : Space k}

def space (S : Subsp X) : Space k where
  obj A := {x : X A // S.mem x}
  map φ x := ⟨X.map φ x.val, S.map φ x.property⟩
  map_id _ := by simp
  map_comp _ _ _ := by simp

end Subsp

end

open Space

/-- A property of affine points holds on a neighborhood of the prime `p`. -/
def Near (p : PrimeSpectrum A) (P : ∀ {B}, (A ⟶ B) → Prop) : Prop :=
  ∃ s ∉ p.asIdeal, ∀ ⦃B⦄ (φ : A ⟶ B), IsUnit (φ s) → P φ

/-- A property of affine points holds locally everywhere. -/
def ZLocal (A : CommAlgCat.{0} k) (P : ∀ {B}, (A ⟶ B) → Prop) : Prop :=
  ∀ p, Near p P

/-- Zariski sheaves. We use the formulation in terms of covering sieves:
for a subfunctor S of Spec A containing some cover by basic opens, maps from
S to X are the same as maps from Spec A to X. -/
class Zariski (X : Space k) : Prop where
  existsUnique_glue {A : CommAlgCat.{0} k} (S : Subsp (Spec A))
    (h : ZLocal A S.mem) (f : S.space ⟶ X) :
    ∃! x : X A, ∀ ⦃B⦄ (φ : A ⟶ B) (hφ : S.mem φ), X.map φ x = f.app ⟨φ, hφ⟩

variable {X Y Z : Space k}

/-- Affine schemes. -/
def IsAffine (X : Space k) : Prop :=
  ∃ A, Nonempty (Spec A ≅ X)

variable (k) in
/-- Type of properties of spaces over an affine. -/
abbrev RelProperty :=
  ∀ {A : CommAlgCat.{0} k} {X : Space k}, (X ⟶ Spec A) → Prop

/-- A morphism has property `P` relatively if `P` holds for every base
change to an affine. -/
def Relative (P : RelProperty k) (f : X ⟶ Y) : Prop :=
  ∀ ⦃A T⦄ ⦃i : T ⟶ X⦄ ⦃f' : T ⟶ Spec A⦄ ⦃j : Spec A ⟶ Y⦄, IsPullback i f' f j → P f'

def Affine (f : X ⟶ Y) : Prop :=
  Relative (fun {_ X} _ => IsAffine X) f

abbrev RingProperty :=
  ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop

/-- Affine, with a ring property on all affine base changes. -/
structure AffineWith (P : RingProperty) (f : X ⟶ Y) : Prop where
  affine : Affine f
  ring : ∀ ⦃A B : CommAlgCat.{0} k⦄ ⦃φ : A ⟶ B⦄ ⦃i j⦄,
    IsPullback i (Spec.map φ) f j → P φ.hom.toRingHom

/-- Closed immersion: affine defined on affine base changes by surjections. -/
abbrev ClosedImm (f : X ⟶ Y) : Prop :=
  AffineWith (fun φ => Function.Surjective φ) f

def IsQuasiCompact (X : Space k) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (A : ι → CommAlgCat.{0} k) (x : ∀ i, X (A i)),
    ∀ t : X.Pt, ∃ i, t ∈ Set.range (point (x i))

/-- Quasi-compact morphism. -/
def QuasiCompact (f : X ⟶ Y) : Prop :=
  Relative (fun {_ X} _ => IsQuasiCompact X) f

/-- Generic points are smaller in the specialization order. -/
instance : Preorder X.Pt where
  le x y := x ⤳ y
  le_refl _ := specializes_refl _
  le_trans _ _ _ := Specializes.trans

/-- Dimension of the closure of a point. -/
def dimCl (x : X.Pt) : ℕ∞ := Order.coheight x

/-- Pure dimension: all generic points have closures of dimension `n`.
Allows the empty scheme. -/
def PureDim (X : Space k) (n : ℕ) : Prop := ∀ x : X.Pt, IsMin x → dimCl x = n

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands

open IsDedekindDomain _root_.NumberField

abbrev FinPlace (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

noncomputable def FinPlace.q {K : Type} [Field K] [NumberField K] (v : FinPlace K) : ℕ :=
  Ideal.absNorm v.asIdeal

def integers (L : Type) [NormedField L] [IsUltrametricDist L] : ValuationSubring L :=
  NormedField.valuation.valuationSubring

abbrev resField (L : Type) [NormedField L] [IsUltrametricDist L] :=
  IsLocalRing.ResidueField (integers L)

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Challenges.Hasse

open _root_.CategoryTheory _root_.NumberField AG Space Filter Function
open scoped _root_.Topology

section
variable {k : Type} [CommRing k] {X Y : Space k}

def onPoints (f : X ⟶ Y) : X.Pt → Y.Pt :=
  Pt.lift (fun x => point (f.app x)) (by
    intro A B φ x p
    rw [f.naturality]
    exact (Quot.sound (r := PointRep.Rel (X := Y)) ⟨φ, rfl, rfl⟩).symm)

def Chart {A} (x : X A) : Prop :=
  let f := ofPoint x
  Mono f ∧ IsOpen (Set.range (onPoints f)) ∧
    ∀ ⦃B⦄ (y : X B), (∀ p, point y p ∈ Set.range (onPoints f)) → ∃ z, f.app z = y

/-- Zariski sheaves admitting an affine open cover. -/
def Scheme (X : Space k) : Prop :=
  Zariski X ∧ Small.{0} X.Pt ∧
    ∀ p : X.Pt, ∃ A, ∃ x : X A, Chart x ∧ p ∈ Set.range (point x)

def diagonalMap (f : X ⟶ Y) : X ⟶ pb f f where
  app x := ⟨(x,x), rfl⟩
  naturality _ _ := rfl

/-- Smooth and proper, tested after all affine base changes. -/
structure SmoothProper (f : X ⟶ Y) : Prop where
  scheme : Relative (fun {_ U} _ => Scheme U) f
  smooth : Relative (fun {A U} g => ∀ ⦃B⦄ (x : U B), Chart x →
    RingHom.Smooth (show A ⟶ B from g.app x).hom.toRingHom) f
  compact : QuasiCompact f
  separated : ClosedImm (diagonalMap f)
  closed : Relative (fun g => IsClosedMap (onPoints g)) f

end

abbrev base (R : Type) [CommRing R] : Space ℤ := Spec (.of ℤ R)

structure Variety (R : Type) [CommRing R] where
  obj : Over (base R)
  ok : SmoothProper obj.hom

variable {R S : Type} [CommRing R] [CommRing S]

abbrev induced (f : R →+* S) : base S ⟶ base R :=
  Spec.map (CommAlgCat.ofHom f.toIntAlgHom)

def change (Y : Variety R) (f : R →+* S) : Over (base S) :=
  Over.mk (pb.snd Y.obj.hom (induced f))

variable {F : Type} [Field F] [NumberField F]

/-- The completion at v and an algebraic closure of its residue field. -/
structure LocalField (v : FinPlace F) where
  K : Type
  [field : NontriviallyNormedField K]
  [complete : CompleteSpace K]
  [ultra : IsUltrametricDist K]
  emb : F →+* K
  dense : DenseRange emb
  norm : ∃ (b : NNReal) (hb : 1 < b), ∀ x : F, ‖emb x‖ = v.adicAbv hb x
  [finite : Finite (resField K)]
  Ω : Type
  [fieldΩ : Field Ω]
  [alg : Algebra (resField K) Ω]
  [closed : IsAlgClosed Ω]
  [algebraic : Algebra.IsAlgebraic (resField K) Ω]

attribute [instance] LocalField.field LocalField.complete LocalField.ultra LocalField.finite
  LocalField.fieldΩ LocalField.alg LocalField.closed LocalField.algebraic

variable {v : FinPlace F} (D : LocalField v) (X : Variety F) (T : Variety (integers D.K))

def Model : Prop :=
  let Y := change T (algebraMap _ D.K)
  ∃ i, IsPullback i Y.hom X.obj.hom (induced D.emb)

abbrev SpecialPoint :=
  Over.mk (induced (algebraMap (resField D.K) D.Ω)) ⟶
    change T (IsLocalRing.residue (integers D.K))

def frobenius (x : SpecialPoint D T) : SpecialPoint D T :=
  letI := Fintype.ofFinite (resField D.K)
  let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic (resField D.K) D.Ω)⁻¹
  Over.homMk (induced (σ : D.Ω →+* D.Ω) ≫ x.left) (by
    erw [Category.assoc, Over.w]
    change induced ((σ : D.Ω →+* D.Ω).comp (algebraMap (resField D.K) D.Ω)) = _
    rw [show (σ : D.Ω →+* D.Ω).comp (algebraMap (resField D.K) D.Ω) =
      algebraMap (resField D.K) D.Ω from RingHom.ext σ.commutes]
    rfl)

/-- Closed points of the special fiber as finite Frobenius orbits. -/
abbrev ClosedPoint :=
  {s : Set (SpecialPoint D T) // ∃ x, 0 < minimalPeriod (frobenius D T) x ∧
    s = Set.range fun n => (frobenius D T)^[n] x}

def degree (c : ClosedPoint D T) : ℕ := minimalPeriod (frobenius D T) c.2.choose

/-- At a good place, the alternating product gives the zeta function of
the special fiber, coefficient by coefficient. -/
def LocalZeta (d : ℕ) (P : ℕ → Polynomial ℂ) : Prop :=
  ∀ n : ℕ, ∀ᶠ S : Finset (ClosedPoint D T) in atTop,
    PowerSeries.coeff n (∏ c ∈ S, ((1 - Polynomial.X ^ degree D T c : Polynomial ℂ) :
      PowerSeries ℂ)⁻¹) =
    PowerSeries.coeff n (∏ i ∈ Finset.range (2*d+1),
      if Even i then (P i : PowerSeries ℂ)⁻¹ else (P i : PowerSeries ℂ))

def polynomial (α : Multiset ℂ) : Polynomial ℂ :=
  (α.map (1 - Polynomial.C · * Polynomial.X)).prod

def factor (P : FinPlace F → Polynomial ℂ) (s : ℂ) (v : FinPlace F) : ℂ :=
  ((P v).eval ((v.q : ℂ)^(-s)))⁻¹

/-- Analytic continuation, completion, functional equation and Riemann hypothesis
for the degree-m factor. Orders are negative at poles. -/
def AnalyticLaw (m : ℕ) (P : FinPlace F → Polynomial ℂ) : Prop :=
  ∃ (L Λ : ℂ → ℂ) (C : ℝ) (μ : Multiset ℂ) (ε : ℂ) (t : ℕ),
    Meromorphic L ∧ Meromorphic Λ ∧ 0 < C ∧
    (∀ a ∈ μ, a.im = 0 ∧ -(m : ℝ)/2 ≤ a.re) ∧
    (∀ s : ℂ, 1 + (m : ℝ)/2 < s.re →
      meromorphicOrderAt L s = 0 ∧ Summable (fun v => ‖factor P s v - 1‖) ∧
      HasProd (factor P s) (L s) ∧
      Λ s = Complex.exp ((Real.log C : ℂ)/2 * (s + -(((m : ℂ)+1)/2))) *
        (μ.map fun a => Complex.Gammaℝ (s + a)).prod * L s) ∧
    (ε = 1 ∨ ε = -1) ∧ (∀ s, Λ s = ε * Λ ((m : ℂ)+1-s)) ∧
    (∀ s, meromorphicOrderAt L s < 0 → s = (m : ℂ)/2+1) ∧
    (Odd m → t = 0) ∧
    meromorphicOrderAt Λ ((m : ℂ)/2) = ↑(-(t : ℤ)) ∧
    meromorphicOrderAt Λ ((m : ℂ)/2+1) = ↑(-(t : ℤ)) ∧
    (∀ s, meromorphicOrderAt Λ s < 0 → s = (m : ℂ)/2 ∨ s = (m : ℂ)/2+1) ∧
    (∀ s, 0 < meromorphicOrderAt Λ s → s.re = ((m : ℝ)+1)/2)

/-- Hasse–Weil for smooth proper varieties of pure dimension over number fields.
At every place of good reduction the weight separates the cohomological factors
of the local zeta function. At bad places the theorem supplies the factors.
The completed L-function has no poles in odd degree. -/
theorem hasseWeil (F : Type) [Field F] [NumberField F] :
    ∃ D : ∀ v : FinPlace F, LocalField v, ∀ (X : Variety F) (d : ℕ),
      PureDim X.obj.left d →
      ∃ α : ℕ → FinPlace F → Multiset ℂ,
        (∀ᶠ v in cofinite, ∃ T, Model (D v) X T) ∧
        (∀ v T, Model (D v) X T → LocalZeta (D v) T d (fun m => polynomial (α m v))) ∧
        ∀ m, (∀ v T, Model (D v) X T → ∀ z ∈ α m v, ‖z‖ = (v.q : ℝ) ^ ((m : ℝ)/2)) ∧
          (∀ v, 0 ∉ α m v) ∧
          (∀ v, ∀ z ∈ α m v, ‖z‖ ≤ (v.q : ℝ) ^ ((m : ℝ)/2)) ∧
          (∀ v i, (polynomial (α m v)).coeff i ∈ (algebraMap ℚ ℂ).range) ∧
          AnalyticLaw m (fun v => polynomial (α m v)) := by
  sorry

end OAI.NumberTheory.Langlands.Challenges.Hasse
