module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes.Haar
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes

open CategoryTheory Limits Laurent
open scoped ENNReal

variable {S : TestSite} {D : Display S} {H : Haar D}

/-! ### Some terminology in Δ -/

section
variable {X Y : D.Δ}

def UD (X : D.Δ) : Prop := ∀ n : ℕ, 0 < n → IsIso (n • 𝟙 X)
def TF (X : D.Δ) : Prop := ∀ n : ℕ, 0 < n → Mono (n • 𝟙 X)

/-- Union of the factorial torsion exhausts X. -/
def Torsion (X : D.Δ) : Prop :=
  IsLUB (Set.range fun n : ℕ => kernelSubobject (n.factorial • 𝟙 X)) ⊤

def DivPart (T : Subobject X) : Prop :=
  IsGLB (Set.range fun n : ℕ => imageSubobject (n.factorial • 𝟙 X)) T

def Primary (p : Nat.Primes) (T : Subobject X) : Prop :=
  IsLUB (Set.range fun n : ℕ => kernelSubobject (p.val ^ n • 𝟙 X)) T

/-- Reflection into objects satisfying P. E.g., Hull UD is rationalization. -/
def Hull (P : D.Δ → Prop) (i : X ⟶ Y) : Prop :=
  P Y ∧ ∀ Z, P Z → Function.Bijective (fun f : Y ⟶ Z => i ≫ f)

def Inverts (p : Nat.Primes) (X : D.Δ) : Prop :=
  IsIso (p.val • 𝟙 X)

abbrev modOut (n : ℕ) (X : D.Δ) := cokernel (n • 𝟙 X)
abbrev modπ (n : ℕ) (X : D.Δ) := cokernel.π (n • 𝟙 X)

/-- X is the limit of its reductions. The condition on g says the
family is compatible under reduction. -/
def Complete (p : Nat.Primes) (X : D.Δ) : Prop :=
  ∀ W (g : ∀ n : ℕ, W ⟶ modOut (p.val ^ n) X),
    (∀ m n : ℕ, m ≤ n → ∀ r, modπ (p.val ^ n) X ≫ r = modπ (p.val ^ m) X →
      g n ≫ r = g m) →
      ∃! h, ∀ n, h ≫ modπ (p.val ^ n) X = g n

def PCompact (p : Nat.Primes) (U : D.Δ) : Prop :=
  Complete p U ∧ ∀ n : ℕ, entropy (modOut (p.val ^ n) U) ≠ ⊤

/-- p-compact torsion-free U and X=U[1/p]. -/
def Chart (p : Nat.Primes) {U : D.Δ} (i : U ⟶ X) : Prop :=
  PCompact p U ∧ TF U ∧ Hull (Inverts p) i

def PBan (p : Nat.Primes) (X : D.Δ) : Prop :=
  ∃ (U : D.Δ) (i : U ⟶ X), Chart p i

/-! ### Integral forms (the version with finite Banach target) -/

def Disc (H : Haar D) (X : D.Δ) : Prop := LC X ∧ H.vol (point X) ≠ ⊥
def Compact (H : Haar D) (X : D.Δ) : Prop := LC X ∧ H.vol (whole X) ≠ ⊤

/-- An integral form. Closedness of the image is automatic here from
compactness of the quotient; see Haar.closed_image. -/
def IsForm (H : Haar D) (f : X ⟶ Y) : Prop :=
  let Λ := imageSubobject f
  Disc H X ∧ FiniteBan Y ∧ entropy (kernel f) ≠ ⊤ ∧
    Disc H Λ ∧ Compact H (cokernel Λ.arrow)

/-- Normalization of a coordinate on the Y (ambient space) Haar line:
add the length of the finite kernel to lattice measure. -/
def RealOrigin (H : Haar D) (f : X ⟶ Y) (c : ℝ) : Prop :=
  let Λ := imageSubobject f
  ∃ a b,
    translate H.vol a (point Λ) = 0 ∧
    translate H.vol b (whole (cokernel Λ.arrow)) = 0 ∧
    c = a + b - H.defect Λ.arrow (cokernel.π Λ.arrow) + (entropy (kernel f)).toReal

end

/-! ### The local data, including the matrix law -/

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Local vector spaces of class V (finite real Banach objects,
or p-Banach objects). They are locally compact. The dimension and
scalars are pinned below, and we have the matrix log determinant law. -/
structure VectorTheory (H : Haar D) (K : Type) [NontriviallyNormedField K] (V : D.Δ → Prop) where
  dim : D.Δ → ℝ
  scalar {X} (h : V X) : K →+* End X
  lc {X} : V X → LC X
  nonnegative {X} : V X → 0 ≤ dim X
  zero {X} : V X → (dim X = 0 ↔ IsZero X)
  iso {X Y} (e : X ≅ Y) : V X → V Y ∧ dim X = dim Y
  sum {X Y} : V X → V Y → V (X ⊞ Y)
  additive {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SES f g → V X → V Y → V Z → dim Y = dim X + dim Z
  linear {X Y} (h : V X) (k : V Y) (f : X ⟶ Y) (c : K) :
    (scalar h c : X ⟶ X) ≫ f = f ≫ (scalar k c : Y ⟶ Y)
  matrix {X} (h : V X) {n : ℕ} (P : Matrix (Fin n) (Fin n) K) :
    P.det ≠ 0 →
    let F := fun _ : Fin n => X
    LC (⨁ F) ∧ ∃ f : (⨁ F) ⟶ (⨁ F),
      (∀ i j, biproduct.ι F j ≫ f ≫ biproduct.π F i = scalar h (P i j)) ∧
      IsIso f ∧
      H.logDet f = dim X * Real.log ‖P.det‖

structure Arch (H : Haar D) extends VectorTheory H ℝ FiniteBan where
  cut {X Y Z} (h : FiniteBan Y) (f : X ⟶ Y) (g : Y ⟶ Z) :
    SES f g → LC Z → (∀ c, f ≫ (scalar h c : Y ⟶ Y) ≫ g = 0) →
      FiniteBan X ∧ FiniteBan Z
  pin {X} (h : FiniteBan X) (B : Balls X) (σ) (g : Ban B σ) :
    σ = scalar h ∧ dimension B = ENNReal.ofReal (dim X)

theorem pFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

attribute [local instance] pFact

structure Adic (H : Haar D) (p : Nat.Primes)
    extends VectorTheory H ℚ_[p.val] (PBan p) where
  compact {U} : PCompact p U → Compact H U
  embeds {U X} (i : U ⟶ X) : Chart p i → Mono i ∧ Disc H (cokernel i)
  /-- Restrict and project a chart. For example, use for a closed linear
  subgroup and quotient. -/
  cut {U X Y Z} (b : U ⟶ Y) (f : X ⟶ Y) (g : Y ⟶ Z) :
    Chart p b → SES f g → LC Z → Inverts p Z →
      ∃ (W T : D.Δ) (f' : W ⟶ U) (g' : U ⟶ T) (a : W ⟶ X) (c : T ⟶ Z),
        SES f' g' ∧ a ≫ f = f' ≫ b ∧ b ≫ g = g' ≫ c ∧ Chart p a ∧ Chart p c
  dimension {U X} (i : U ⟶ X) : Chart p i →
    dim X = (entropy (modOut p.val U)).toReal / Real.log p.val
  /-- Action of integral scalars agrees on every chart with the usual
  action mod p^n. -/
  pin {X} (h : PBan p X) {U} (i : U ⟶ X) (a : ℤ_[p.val]) :
    Chart p i →
      ∃ b : U ⟶ U, b ≫ i = i ≫ (scalar h (a : ℚ_[p.val]) : X ⟶ X) ∧
        ∀ n : ℕ, b ≫ modπ (p.val ^ n) U = a.appr n • modπ (p.val ^ n) U
  /-- Balls defined using any chart give a good gauge. (At radius t>0
  the ball is p^n U, with p^{-n} the largest power ≤ t.) -/
  ball {X} (h : PBan p X) {U} (i : U ⟶ X) :
    Chart p i →
      ∃ B : Balls X, Good B ∧ ∀ t > 0,
        B t = push (i ≫ (scalar h (p.val ^ (-⌊Real.logb p.val t⌋)) : X ⟶ X)) (whole U)

/-! ### Setting -/

abbrev Place := Option Nat.Primes

/-- Exact functor (both left and right exact). -/
def ExactF {C D' : Type*} [Category* C] [Category* D'] (F : C ⥤ D') : Prop :=
  PreservesFiniteLimits F ∧ PreservesFiniteColimits F

/-- Data; see Realizations for the assertions.

A integral forms, Q rational category, rat localization modulo N.
d is the discrete-component functor. u gives the actual integral
forms, i.e. the arrows. G generic fiber (d tensored with ℚ, then
descended), M completion, B realizations; η,σ,i,j the natural maps.

origin is the coordinate of the integral origin (i.e., relative to
the unshifted Haar coordinates; see μ and RealOrigin). -/
structure Context (H : Haar D) where
  arch : Arch H
  adic (p : Nat.Primes) : Adic H p
  A : Type 1
  [cat : LargeCategory A]
  [ab : Abelian A]
  N : ObjectProperty A
  Q : Type 1
  [catQ : SmallCategory Q]
  [abQ : Abelian Q]
  rat : A ⥤ Q
  d : A ⥤ D.Δ
  G : Q ⥤ D.Δ
  M (p : Nat.Primes) : A ⥤ D.Δ
  B (v : Place) : Q ⥤ D.Δ
  η : d ⟶ rat ⋙ G
  σ (v : Place) : G ⟶ B v
  u : d ⟶ rat ⋙ B none
  i (p : Nat.Primes) : d ⟶ M p
  j (p : Nat.Primes) : M p ⟶ rat ⋙ B (some p)
  rank : Q → ℝ
  origin (v : Place) : A → ℝ
  [rat_additive : rat.Additive]
  [realize_additive (v : Place) : (B v).Additive]

attribute [instance] Context.cat Context.ab Context.catQ Context.abQ
attribute [instance] Context.rat_additive Context.realize_additive

variable (C : Context H)

abbrev Context.target := C.rat ⋙ C.B none

def Context.Lattice (L : C.A) : Prop := Mono (C.u.app L)

abbrev Context.T (L : C.A) := kernel (C.u.app L)

def Context.OfRank (v : Place) (X : D.Δ) (r : ℝ) : Prop :=
  match v with
  | none => FiniteBan X ∧ C.arch.dim X = r
  | some p => PBan p X ∧ (C.adic p).dim X = r

structure Model (X : C.Q) where
  form : C.A
  e : C.rat.obj form ≅ X

def standard (L : C.A) : Model C (C.rat.obj L) := ⟨L, Iso.refl _⟩

def UDModel {C : Context H} {X : C.Q} (m : Model C X) : Prop :=
  IsZero (C.target.obj m.form) ∧ UD (C.d.obj m.form)

/-! ### Realizations -/

structure Realizations : Prop where
  -- A is the category of forms; componentwise exactness
  form (L) : IsForm H (C.u.app L)
  all_forms {X Y} (f : X ⟶ Y) (h : IsForm H f) :
    ∃ (L : C.A) (a : X ≅ C.d.obj L) (b : Y ≅ C.target.obj L),
      a.hom ≫ C.u.app L = f ≫ b.hom
  square {L L' : C.A} (a : C.d.obj L ⟶ C.d.obj L')
      (b : C.target.obj L ⟶ C.target.obj L') :
    a ≫ C.u.app L' = C.u.app L ≫ b →
      ∃ f, C.d.map f = a ∧ C.target.map f = b
  d_faithful : C.d.Faithful
  d_exact : ExactF C.d
  -- C.target exact by rat_exact and exact below

  -- Q is the Serre quotient
  null (L) : C.N L ↔ IsZero (C.target.obj L) ∧ Torsion (C.d.obj L)
  serre : C.N.IsSerreClass
  localization : letI := serre; C.rat.IsLocalization C.N.isoModSerre
  rat_exact : ExactF C.rat
  models (X : C.Q) : Nonempty (Model C X)

  -- G is generic fiber
  generic (L) : Hull UD (C.η.app L)
  G_faithful : C.G.Faithful
  G_exact : ExactF C.G

  -- M is completion; B and σ are the realization and comparison
  M_exact (p) : ExactF (C.M p)
  M_compact (p L) : PCompact p ((C.M p).obj L)
  M_reductions (p : Nat.Primes) (L) (n : ℕ) :
    let k := p.val ^ n
    ∃ e : modOut k (C.d.obj L) ≅ modOut k ((C.M p).obj L),
      modπ k _ ≫ e.hom = (C.i p).app L ≫ modπ k _
  finite_place (p L) : Hull (Inverts p) ((C.j p).app L)
  comparison_arch (L) :
    C.η.app L ≫ (C.σ none).app (C.rat.obj L) = C.u.app L
  comparison_adic (p L) :
    C.η.app L ≫ (C.σ (some p)).app (C.rat.obj L) = (C.i p).app L ≫ (C.j p).app L
  exact (v) : ExactF (C.B v)

  -- Dimension and kernel formulas
  realizes (v X) : C.OfRank v ((C.B v).obj X) (C.rank X)
  realized_image (v) {X Y} (f : X ⟶ Y) :
    C.OfRank v (image ((C.B v).map f)) (C.rank (image f))
  closed (v) {X Y} (f : X ⟶ Y) (b : Balls ((C.B v).obj Y)) (g : Good b) :
    let Z := push ((C.B v).map f) (whole _)
    closureTest b Z = Z
  comparison_kernel (v L) :
    let f := (C.σ v).app (C.rat.obj L)
    ∃ W : Subobject (C.T L), DivPart W ∧
      ∃ e : (W : D.Δ) ≅ kernel f,
        e.hom ≫ kernel.ι f = W.arrow ≫ kernel.ι (C.u.app L) ≫ C.η.app L

  -- Lattice consequences
  injective (v L) (h : C.Lattice L) (X) :
    Function.Injective (fun f : X ⟶ C.rat.obj L => (C.B v).map f)
  detects_mono (v L) (h : C.Lattice L) (Y) (f : C.rat.obj L ⟶ Y) :
    Mono ((C.B v).map f) → Mono f
  index (L) (h : C.Lattice L) (m : ℕ) (hm : 1 < m) :
    entropy (modOut m (C.d.obj L)) =
      ENNReal.ofReal (C.rank (C.rat.obj L) * Real.log m)
  separated (L) (h : C.Lattice L) (p : Nat.Primes) :
    IsGLB (Set.range fun n : ℕ => imageSubobject (p.val ^ n • 𝟙 (C.d.obj L))) ⊥

  -- Interpretation of rank-zero objects
  ud (X) (h : C.rank X = 0) : ∃ m : Model C X, UDModel m
  ud_identifies (X) (m : Model C X) (h : UDModel m) :
    entropy (C.d.obj m.form) ≠ ⊤ ∧ IsIso (C.η.app m.form ≫ C.G.map m.e.hom)
  full_zero (X Y) (h : C.rank Y = 0) :
    Function.Surjective (fun f : X ⟶ Y => C.G.map f)
  onto_zero (Y : D.Δ) (h : UD Y) (k : entropy Y ≠ ⊤) :
    ∃ X, C.rank X = 0 ∧ Nonempty (C.G.obj X ≅ Y)

/-! ### Product formula -/

variable {C} {X Y Z : C.Q}

/-- Model origin: transport along m.e. -/
def μ (v : Place) (m : Model C X) : ℝ :=
  C.origin v m.form - H.logDet ((C.B v).map m.e.hom)

/-- The SES discrepancy with respect to given models. -/
def discrepancy (v : Place) (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Model C X) (y : Model C Y) (z : Model C Z) : ℝ :=
  H.defect ((C.B v).map f) ((C.B v).map g) + μ v y - μ v x - μ v z

/-- Likewise for local log determinant with given models. -/
def changeOf (v : Place) (f : X ⟶ Y) (x : Model C X) (y : Model C Y) : ℝ :=
  H.logDet ((C.B v).map f) + μ v y - μ v x

variable (C)

structure ProductFormula : Prop extends Realizations C where
  arch_origin (L) : RealOrigin H (C.u.app L) (C.origin none L)
  chart (p L) : Chart p (image.ι ((C.j p).app L))
  adic_origin (p L) :
    ∃ W : Subobject (C.T L), Primary p W ∧ entropy (W : D.Δ) ≠ ⊤ ∧
      translate H.vol (C.origin (some p) L) (push ((C.j p).app L) (whole _))
        = -(entropy (W : D.Δ) : EReal)
  product {X₁ X₂ X₃} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (s : SES f g)
      (x : Model C X₁) (y : Model C X₂) (z : Model C X₃) :
    HasSum (fun v => discrepancy v f g x y z) 0
  integral (v) {L M N} (f : L ⟶ M) (g : M ⟶ N) (s : SES f g) :
    discrepancy v (C.rat.map f) (C.rat.map g)
      (standard C L) (standard C M) (standard C N) = 0
  iso {X₁ X₂} (f : X₁ ⟶ X₂) (h : IsIso f) (x : Model C X₁) (y : Model C X₂) :
    HasSum (fun v => changeOf v f x y) 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes
