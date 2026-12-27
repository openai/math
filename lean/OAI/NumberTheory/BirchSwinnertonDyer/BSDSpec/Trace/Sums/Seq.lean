module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

/-- Aggregate by norm, used when fibers finite. -/
def aggregate {ι : Type*} (q : ι → ℕ) (c : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ v ∈ {v | q v = n}, c v

def Growth (d : ℕ → ℂ) (α : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ n, 2 ≤ n → ‖d n‖ ≤ C * (n : ℝ) ^ α

def logAt (X : ℝ) (n : ℕ) : ℝ := log ((n : ℝ) / X)
def weight (n : ℕ) : ℝ := log n / (n : ℝ)

/-- The sums. Used with compactly supported test so finite. -/
def test (d : ℕ → ℂ) (X : ℝ) (ψ : ℝ → ℂ) : ℂ :=
  ∑ᶠ n ∈ Ici 2, (weight n : ℂ) * d n * ψ (logAt X n)

def Mild (d : ℕ → ℂ) (α : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
  ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
    ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ k, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ R) →
        ‖test d X ψ‖ ≤ C * X ^ (α - 1/2 + ε) * R

/-- Discrepancy, subtracting the main term `M y^r`. -/
def L (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) (ψ : ℝ → ℂ) : ℂ :=
  test d X ψ - M * (↑(X ^ r) : ℂ) * ∫ t : ℝ, (Real.exp (r*t) : ℂ) * ψ t

/-- Discrepancy up to a cutoff. -/
def S (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) : ℂ :=
  (∑ᶠ n ∈ {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X}, (Real.log n : ℂ) * d n) -
    M * (↑(X ^ (r+1) / (r+1)) : ℂ)

def l2 (g : ℝ → ℂ) (μ : Measure ℝ := volume) : ℝ := √(∫ t, ‖g t‖^2 ∂μ)
def B (Z : ℝ) := (Z+1)/2
def maxBeta (Z : ℝ) := min (Z/2) 1

/-- Varying-test estimate, with T playing `X^a`. -/
def Varies (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
  ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ T : ℝ, 1 ≤ T →
    ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ ⌈B Z⌉₊, l2 (iteratedDeriv j ψ) ≤ T^j * R) →
        ‖L d r M X ψ‖ ≤ C * X ^ (α - 1/2 + ε) * T ^ (B Z) * R

def phase (t ξ : ℝ) : ℂ := Complex.exp (-Complex.I * t * ξ)
def hat (f : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ t, f t * phase t ξ
def F (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  L d r M X (fun t => f t * phase t ξ)

def H (Y β : ℝ) := Y ^ (1-β)
def Zone (Y : ℝ) (I : Set ℝ) : Prop :=
  I = Icc Y (2*Y) ∨ I = Icc (-2*Y) (-Y) ∨ (Y = 1 ∧ I = Icc (-1) 1)

def Apart {ι : Type*} (a b : ι → ℝ) : Prop :=
  (∀ i, a i ≤ b i) ∧ Pairwise (fun i j => Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)))

/-- Sum of L² norms on disjoint intervals of length H. -/
def Packs (g : ℝ → ℂ) (H M : ℝ) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℝ), Apart a (fun i => a i + H) →
    ∑ i, l2 g (volume.restrict (Ioc (a i) (a i + H))) ≤ M

def Band (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 1 ≤ Y → ∀ I, Zone Y I →
    Packs (I.indicator (F d r M X f)) (H Y β) (C * X ^ (α - 1/2 + ε) * Y ^ (B Z))

/-- Package: in particular, by `SeqGoal`, both `Varies` and `Sharp`. -/
structure Rate (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z : ℝ) : Prop where
  r_nonneg : 0 ≤ r
  r_le : r ≤ α
  Z_nonneg : 0 ≤ Z
  growth : Growth d α
  band : Band d α r M Z (maxBeta Z)

def P (Z : ℝ) := Z+2
def U (Z β : ℝ) := P Z - β
def gamma (Z β s : ℝ) :=
  min (1/2) (min ((1+(1-β)/s) / U Z β) (1 / (P Z - 1)))
def delta (Z β s : ℝ) :=
  min ((1-β/s) / U Z β) ((1-1/s) / (P Z - 1))

def cell (X : ℝ) {k : ℕ} (i : Fin k) : Set ℝ :=
  Icc (X + (i.val : ℝ) * X / k) (X + ((i.val : ℝ) + 1) * X / k)

def oscBudget (Z β X k : ℝ) :=
  X ^ (-(1/2 : ℝ)) * k ^ ((P Z - 3) / 2) +
    X ^ (-1 / (P Z - 1)) + (k*X) ^ (-1 / U Z β)

/-- Sharp cutoffs: point, moments, variation, RMS maximal increments. -/
structure Sharp (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z β : ℝ) : Prop where
  point : ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ‖S d r M X‖ ≤ C * X ^ (α + 1 - 1 / U Z β + ε)
  moment : ∀ s : ℝ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ((∫ y in X..(2*X), ‖S d r M y‖^s) / X) ^ (1/s) ≤
        C * X ^ (α + 1 - gamma Z β s + ε)
  variation : ∀ s : ℝ, 1 ≤ s → ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ∀ (k : ℕ) (a b : Fin k → ℝ), Apart a b → (∀ i, X ≤ a i) → (∀ i, b i ≤ 2*X) →
        (∑ i, ‖S d r M (b i) - S d r M (a i)‖^s) ^ (1/s) ≤
          C * X ^ (α + 1 - delta Z β s + ε)
  rms : ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ∀ k : ℕ, 0 < k → ∀ a b : Fin k → ℝ,
      (∀ i, a i ≤ b i) → (∀ i, a i ∈ cell X i) → (∀ i, b i ∈ cell X i) →
        √((∑ i, ‖S d r M (b i) - S d r M (a i)‖^2) / (k : ℝ)) ≤
          C * X ^ (α + 1 + ε) * oscBudget Z β X k

def SeqGoal : Prop :=
  ∀ (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z β : ℝ),
    0 ≤ r → r ≤ α → 0 ≤ Z → 0 ≤ β → β ≤ maxBeta Z →
    Growth d α → Band d α r M Z β →
    Varies d α r M Z ∧ Sharp d α r M Z β

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
