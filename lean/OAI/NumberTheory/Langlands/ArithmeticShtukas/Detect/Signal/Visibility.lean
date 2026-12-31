module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.API
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# From rough visibility at an actual donor to uniform visibility

API. Aperture estimates have modulus of continuity a root of degree `g`.
Can use two different constants at the **same** degree:
* small/fixed one for pricing (think donor q),
* possibly enormous one for visibility on positive iterates
  (think donor p).

Prices are parametrized by height `u≥1`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
open CategoryTheory

variable {C : TriCat.{0}}

/-- `b` geometric step price heights for the ladder, taking
`s` small steps per path doubling. -/
structure Grid where
  b : ℝ
  g : ℕ
  s : ℕ
  base : 1 < b
  degree : 0 < g
  growth : 2^(g+1) ≤ b^s

def Grid.run (G : Grid) (P : ℝ → Price C) : ℕ → Price C :=
  fun i => P (G.b^i)

def Grid.ready (G : Grid) (P : ℝ → Price C) : Prop :=
  ∀ u : ℝ, 1 ≤ u → Adjacent (P u) (P (u*G.b))

def Grid.Fits (G : Grid) (r : ℝ) (j : ℕ) : Prop :=
  0 < j ∧ r * (256*j)^G.g ≤ 1

structure Loss (P : Price C) (T : C ⥤ C) (δ : ℝ) : Prop where
  phase : P.Sends P T δ
  mass (X) : P.mass (T.obj X) ≤ (1+δ)*P.mass X

/-- Rate with aperture budget `r`, incorporating a choice of units. -/
structure Rate (P : ℝ → Price C) (g : ℕ) (a : Bow C) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  src (u) : 1 ≤ u → (P u).Sends (P u) a.A 0
  loss (u δ) : 1 ≤ u → 0 < δ → δ ≤ 1 → r ≤ δ^g*u → Loss (P u) a.T δ

/-- Interpolate in aperture (need positive integer multiples). The
`m` further transfers on the output motivate using interchange here. -/
def Aperture (P : ℝ → Price C) (a : Bow C) (f : C → ℝ) : Prop :=
  ∃ (T : ℕ → C → C) (d : ℕ) (c : ℝ), 0 ≤ c ∧
    T 0 = id ∧ T 1 = a.T.obj ∧
    (∀ u, 1 ≤ u → ∀ (i : ℕ), c*i ≤ u → ∀ X, (P u).mass (T i X) ≤ 2 * (P u).mass X) ∧
    ∀ m : ℕ, ∀ X, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
        ∀ i : ℕ, q.eval (i:ℝ) = f ((a^m).T.obj (T i X))

/-- Visibility estimate on positive iterates. Think `f` a
plaque measurement at an actual creator donor. -/
def Glow (P : ℝ → Price C) (g : ℕ) (a : Bow C) (f : C → ℝ) : Prop :=
  ∃ (N k : ℕ) (c : ℝ), 0 < c ∧
    ∀ (j : ℕ), 0 < j → ∀ u, 1 ≤ u → c*(j:ℝ)^g ≤ u →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        Estimate (P u) (a^j) (fun X => f ((a^(j*N)).T.obj X))
          (7/16) (c / ε^k) (c*ε)

structure Measured (P : ℝ → Price C) (a : Bow C) (f : C → ℝ) (M : ℝ) : Prop where
  charge : IsCharge f
  scales (u) : 1 ≤ u → ∀ k : ℕ, ∃ z, Scales (P u) (a^k) f z
  pos : 0 < M
  bound (X) : |f X| ≤ M*(P 1).mass X

structure Visibility : Prop where
  sharpen : ∀ ⦃C : TriCat.{0}⦄ ⦃P : ℝ → Price C⦄ ⦃G : Grid⦄ ⦃a : Bow C⦄ ⦃r⦄ ⦃f : C → ℝ⦄ ⦃M⦄ ⦃j⦄,
    G.ready P → Rate P G.g a r → Measured P a f M → G.Fits r j →
    Rough (G.run P) G.s (a^j) f →
    Sharp (G.run P) G.s (a^j) f (cost G.s * M)
  visible : ∀ ⦃C : TriCat.{0}⦄ ⦃P : ℝ → Price C⦄ ⦃G : Grid⦄ ⦃a : Bow C⦄ ⦃r⦄ ⦃f : C → ℝ⦄ ⦃M⦄ ⦃j⦄,
    G.ready P → Rate P G.g a r → Measured P a f M → G.Fits r j →
    Aperture P a f → Glow P G.g a f →
    Sharp (G.run P) G.s (a^j) f (cost G.s * M)
