module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Level
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotDefs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Frob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.PiTensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sheaf

/-!
# Uniform geometric gap for Frobenius pushes

`Board.MasterGap` supplies constants and a uniform rank test on a board.
For all sufficiently large coding sizes n, it applies to input letters
on a thickened curve that come from sufficiently high absolute Frobenius
pushes of a finite-range family of twisted bundles on the surface.

An input letter has a weight (index z). A row is an n²-fold tensor of
letters. The theorem supplies:

* A `Correctable` guarantee on zero-weight rows (pre-outer-push);
* A `WDetect` guarantee on the vacuum;
* A strict normalized rank gap between vacuum and a charged tuple of rows
  (one of weight x, q of weight -x, with generic Brauer obstruction at x).

Rank detection uses a fixed test independent of the weights, level,
bundles and n. It is applied after the outer push, i.e. twisting by wc
and pushing under the tilt U (of scale R, e.g. an iterate of Q).
Vacuum at this stage replaces each row with O(n³).

The choice of U and wc may depend on n (not on the level/bundles).
Choices of gauges in the pushes are arbitrary.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Surf BFlag Detection

/-- Post bundle neutral with prescribed underlying sheaf.
Used only with neutral source bundle. -/
def Pushed {X Y : Scheme.{0}} {i j : Type}
    [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    (f : X ⟶ Y) (E₁ : X.TB i) (E₂ : Y.TB j) : Prop :=
  E₂.Neutral ∧ Nonempty (E₂.sheaf.Equiv (E₁.sheaf.fwd f))

variable {k : Type} [Field k] {d q : ℕ}
    (B : Board k d q)
    {M : Type} [Fintype M] [DecidableEq M]

abbrev row {X : Scheme.{0}} (E : ℤ → X.TB M)
    {J : Type} [Fintype J] [DecidableEq J] (f : J → ℤ) :
    X.TB (J → M) :=
  Scheme.TB.tprod (fun j => E (f j))

/-- Maps to scalar twists, framing at all the marks. -/
def Correctable {h : ℕ} (s : ℕ) (E : (B.D h).TB M) : Prop :=
  ∃ C : Matrix M M (B.D h).R0, E.Hom (B.more s 1) C ∧
    ∀ (hh : 0 < h) (b : Mark d) (p : (B.D h).GeomPt),
      p.center = B.pointD hh b → IsUnit (C.map p.r0)

/-- Vacuum (wv = wc + n³). -/
abbrev VacPush (A wv : ℕ) {R : ℕ} (U : B.Tilt R)
    (V : (B.D (q*A)).TB M) : Prop :=
  Pushed (U.totalD (q*A)) (B.more (ι := Unit) wv 1) V

variable [IsAlgClosed k]

/-- Consequences for rows of n² letters: framing or rank gap as appropriate. -/
structure RowGap (n A T b w : ℕ)
    (test : Test (Band k (Mark d) (q*A) w) q) (δ : ℝ)
    {R : ℕ} (U : B.Tilt R) (wc : ℕ)
    (L : B.Level) (E : ℤ → (B.D (R * (q*A))).TB M)
    (J : Type) [Fintype J] [DecidableEq J] : Prop where
  zero (f : J → ℤ) : (∑ j, f j) = 0 → B.Correctable (n^3) (row E f)
  gap (x : ℤ) (hx : L.Bad x)
      (f : Pos q → J → ℤ) (hf : ∀ i, (∑ j, f i j) = if i = 0 then x else -x)
      {ι₀ ι : Type} [Fintype ι₀] [DecidableEq ι₀] [Nonempty ι₀]
      [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (m₀ : ι₀ → ℤ) (m : ι → ℤ) (hm₀ : Margins b m₀) (hm : Matching m₀ m)
      (V : (B.D (q*A)).TB ι₀) (hV : B.VacPush A (wc + n^3) U V)
      (C : Pos q → (B.D (q*A)).TB ι)
      (hC : ∀ i, Pushed (U.totalD (q*A)) (B.more wc (row E (f i))) (C i)) :
    test.score (fun i => B.slot T m w (C i)) + δ ≤
      test.score (fun _ => B.slot T m₀ w V)

structure RoundGap [Fact (ringChar k).Prime] (n A T b w : ℕ)
    (test : Test (Band k (Mark d) (q*A) w) q) (δ : ℝ)
    {R : ℕ} (U : B.Tilt R) (wc : ℕ) : Prop where
  detect {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (m : ι → ℤ) (hm : Margins b m)
      (V : (B.D (q*A)).TB ι) (hV : B.VacPush A (wc + n^3) U V) :
    B.WDetect m w V ∧ B.WDetect m w (B.more T V)
  eventually_rows (L : B.Level)
      {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (G : ℤ → B.X.TB I)
      (fin : (Set.range G).Finite) (hg : ∀ z, (G z).Charge (L.g ^ z)) :
    ∀ᶠ e : ℕ in atTop,
      ∀ {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
        (E : ℤ → (B.D (R * (q*A))).TB M),
        (∀ z, Pushed (B.frobD e (R * (q*A))) ((G z).pull (B.ι _)) (E z)) →
      ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J = n^2 →
        B.RowGap n A T b w test δ U wc L E J

class MasterGap : Prop where
  gap {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
      {d q : ℕ} (B : Board k d q) :
    ∃ A T b w : ℕ, 0 < A ∧ 0 < T ∧ 0 < b ∧ b + 1 + q*A ≤ w ∧
    ∃ test : Test (Band k (Mark d) (q*A) w) q, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop,
      ∃ R : ℕ, n^40 ≤ R ∧ R ≤ n^41 ∧
      ∃ U : B.Tilt R, U.Over ∧ ∃ wc : ℕ,
        B.RoundGap n A T b w test δ U wc

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
