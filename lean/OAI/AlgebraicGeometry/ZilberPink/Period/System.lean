module

public import Mathlib.Analysis.Matrix.Normed
public import OAI.AlgebraicGeometry.ZilberPink.Period.Tensor
public import OAI.AlgebraicGeometry.ZilberPink.Period.PanelAction
public import OAI.NumberTheory.Transcendence.Geo.SA.ComplexDefs
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags

/-!
# Period systems in affine coordinates

We work on a dense affine open ("base").
An `AffineSystem` bundles:

* the smooth affine model `H` over a number field `H.E`,
  with coordinate ring `H.A`, complex points `H.Pt`, and
  universal cover `H.Mark`;
* a closed embedding into affine space with coordinates providing
  our size convention (for period bounds);
* the root variation `V`: mixed Hodge structures on `H.Mark`,
  arithmetic dyadic system, comparison matrices on `H.Mark` in
  de Rham frames;
* weights of a splitting, in the Betti frame;
* Hodge grades of the de Rham-coordinate frame;
* polynomial presentation of the connection in ambient coordinates;
* a finite covering by sectors `U j`, analytic opens where we can
  choose markings.

A sector consists of affine coordinates of complex points of the base;
`lift` along the sector gives a continuous choice of marking.
`Good` includes that these choices give moderate growth.
The convention from `Panel` is that `P` sends de Rham to Betti coordinates.
Thus in `AffineSystem`, `P` also means this. In
particular the connection on column sections of the trivial bundle
is `d + ω`.

Uses OAI.NumberTheory.Transcendence definitions, especially *Arithmetic estimates* (`PeriodBounds`).
 For the effective Zilber–Pink proof, combining
the dense-chart reduction, sectors, Hodge, packet arguments and
period comparison points of view.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix KaehlerDifferential
open scoped Matrix.Norms.Elementwise

abbrev Form (i n : Type) := i → Matrix n n (MvPolynomial i ℂ)

/-- Evaluate a polynomial one-form. -/
def Form.atVec {i n : Type} [Fintype i] (ω : Form i n) (x v : i → ℂ) : Matrix n n ℂ :=
  ∑ k, v k • (ω k).map (MvPolynomial.eval x)

/-- Defined over the base field. -/
def Form.over {i n : Type} (ω : Form i n) (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ k r c m, (ω k r c).coeff m ∈ E

/-- Lowers the de Rham grading at most one step. -/
def Form.adapted {i n : Type} (ω : Form i n) (g : n → ℤ) : Prop :=
  ∀ k r c, g r < g c - 1 → ω k r c = 0

def Gives {i n : Type} [Fintype i] [DecidableEq n] [Fintype n]
    {H : Hall} (V : Panel 2 H n) (coord : i → H.A) (ω : Form i n) : Prop :=
  ∀ g : Plot H, V.conn.map g.hit =
    ω.atVec (fun k => H.eval (g.pt 0) (coord k)) (fun k => g.hit (D ℚ H.A (coord k)))

structure AffineSystem (i : FI) where
  H : Hall
  coord : i → H.A
  n : FI
  V : Panel 2 H n
  weight : n → ℤ
  grade : n → ℤ
  ω : Form i n
  patch : Type
  U : patch → Set (i → ℂ)
  lift : patch → (i → ℂ) → H.Mark
  /-- Resource bound: width and growth. -/
  bud : ℕ

/-- Dyadic level 4 for transport in the markings. -/
def LevelFour {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    (V : ArithmeticSystem 2 H n) : Prop :=
  ∀ s t r, ‖(V.tr s t r).val - 1‖ ≤ 1/4

namespace AffineSystem

variable {i : FI} (X : AffineSystem i)

def coords (p : X.H.Pt) : i → ℂ := fun k => p (X.coord k)

def place (m : X.H.Mark) : i → ℂ := X.coords (X.H.loc m)

/-- The affine base variety as a set of complex points. -/
def base : Set (i → ℂ) := Set.range X.coords

/-- Comparison in a chosen marking. -/
def P (j : X.patch) (x : i → ℂ) : Matrix.GeneralLinearGroup X.n ℂ :=
  X.V.P (X.lift j x)

/-- Sector-marked. -/
def Here (s : X.H.Mark) : Prop :=
  ∃ j, X.place s ∈ X.U j ∧ X.lift j (X.place s) = s

structure Good : Prop where
  adjoin : Algebra.adjoin X.H.E (Set.range X.coord) = ⊤
  four : LevelFour X.V.toArithmeticSystem
  W (s : X.H.Mark) (p : ℤ) :
    (X.V.fiber s).W p = FlagInterpolation.std (-X.weight) (-p)
  F (s : X.H.Mark) :
    (X.V.fiber s).F = FlagInterpolation.push (X.V.P s).val (FlagInterpolation.std X.grade)
  weight : FlagInterpolation.InScale X.bud X.weight
  grade : FlagInterpolation.InScale X.bud X.grade
  sound : X.V.Sound
  coeff : X.ω.over X.H.E
  gives : Gives X.V X.coord X.ω
  adapted : X.ω.adapted X.grade
  finite : Finite X.patch
  cover : ∀ x ∈ X.base, ∃ j, x ∈ X.U j
  sa (j) : Geo.SA ∅ (fun x => x ∈ X.U j)
  isOpen (j) : IsOpen (Subtype.val ⁻¹' X.U j : Set X.base)
  preconnected (j) : IsPreconnected (X.U j)
  section_lift (j) : ∀ x ∈ X.U j, X.place (X.lift j x) = x
  continuousOn (j) : ContinuousOn (X.lift j) (X.U j)
  growth (j) : ∀ x ∈ X.U j,
    max ‖(X.P j x).val‖ ‖(X.P j x)⁻¹.val‖ ≤ (2 + ‖x‖)^X.bud

/-- Row and column concentrated on one entry. -/
def ScalarCoordinate {n R : Type} [DecidableEq n] [Zero R] (M : Matrix n n R) (k : n) (a : R) : Prop :=
  (∀ j, M j k = if j = k then a else 0) ∧
  (∀ j, M k j = if j = k then a else 0)

/-- A distinguished Tate coordinate in Hodge and dyadic realization. -/
def HasTate : Prop :=
  ∃ k : X.n,
    (∀ s u, ScalarCoordinate ((X.V.fiber s).action u).val k (hodgeChar (-1,-1) u)) ∧
    (∀ s t r, ScalarCoordinate (X.V.tr s t r).val k (X.H.chi 2 r).val)

end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
