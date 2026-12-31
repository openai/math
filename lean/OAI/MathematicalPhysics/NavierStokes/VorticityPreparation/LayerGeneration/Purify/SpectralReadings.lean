module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.LocalFourierGaugeOnHorizontalPlots
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Basics
public import OAI.Analysis.VectorCalculus.Linear

/-!
# Spectral accounts and readings

A `SpectralBudget` gives spectral invariants (x-plot weights and budgets) at the
boundaries of the Stages of sorting and amplification. See
`Account` for what one can do at load, exit and for reconstruction;
see `SpectralBudget.Rule` in Chain for the main application, advancement through
Stages and leakage control. (For these we require the transcript on each
individual stroke.)
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify

open VortexLayer.Spec
open scoped FastVector RealInnerProductSpace

def plane2 (k z : R2) := Complex.exp (Complex.I * (⟪k, z⟫ : ℝ))

/-- On a plot, spectrum in a prescribed set, up to error. The coefficient
budget can be very loose. We record the common frequency lattice even
though it's not needed for leakage control. With mark x or y, one can use
this just on that axis (setting the other component of the plot offset to
zero). -/
def Sieve (p : TierBudgets) (m : Mark) (X : R3) (f : R3 → R3)
    (keep : R2 → Prop) (err : ℝ) : Prop :=
  ∃ (s : Finset R2) (a : R2 → C3),
    (∀ k ∈ s, OnGrid k ∧ keep k) ∧
    ∑ k ∈ s, ‖a k‖ ≤ p.E ^ 50 ∧
    ∀ z ∈ cube2 2, ‖ofRealVec ℂ (plot m X f z) - ∑ k ∈ s, plane2 k z • a k‖ ≤ err

def narrow (p : TierBudgets) := p.κ ^ (0.984 : ℝ)

attribute [trop_rule] narrow.eq_1

def OnCarrier (p : TierBudgets) (Λ : Finset ℝ) (j : ℕ) (q : R2) : Prop :=
  ∃ k ∈ Λ, |q 0 - carrier p j k| ≤ narrow p

def OnDiag (p : TierBudgets) (Λ : Finset ℝ) (j : ℕ) (b : Bool) (q : R2) : Prop :=
  ∃ k ∈ Λ, |q 0 - carrier p j k| ≤ narrow p ∧
    |q 1 - face b * carrier p j k| ≤ narrow p

def OnEither (p : TierBudgets) (Λ : Finset ℝ) (j : ℕ) (q : R2) : Prop :=
  ∃ b, OnDiag p Λ j b q

/-- Away from all the high doubled packets to be detected. -/
def OffDouble (p : TierBudgets) (Λ : Finset ℝ) (j : ℕ) (q : R2) : Prop :=
  ∀ k ∈ Λ, k ≠ 0 →
    p.κ ^ (0.995 : ℝ) ≤ |q 0 - carrier p (j + 1) k| ∨
    p.κ ^ (0.995 : ℝ) ≤ |q 1|

/-- Price for x-plots before the first doubling. -/
structure Opening (p : TierBudgets) (Λ : Finset ℝ) (w : Weight) : Prop where
  nice : Nice p w
  allows : Allows w (p.κ ^ (0.9827 : ℝ))
  cap : Real.exp w.cap ≤ p.b ^ (-200 : ℝ)
  cost (k : ℝ) : k ∈ Λ →
    Real.exp (w.cost (carrier p 0 k • unitVec 0)) ≤ p.b ^ (-100.1 : ℝ)

/-- Price to be paid at release in port coordinates. We do not require
all low modes on-grid. -/
structure ReleasePrice (p : TierBudgets) (Λ : Finset ℝ) (w : Weight) : Prop where
  cap : w.cap ≤ p.tierBudget 149900
  allows : Allows w (narrow p)
  cost (k : ℝ) : k ∈ Λ → ∀ i, ‖perFreq 16 i - k • unitVec 0‖ ≤ 2 →
    Real.exp (w.cost (perFreq 16 i)) ≤ p.tierBudget 201000

structure SpectralBudget (p : TierBudgets) where
  head : ℕ → Weight
  amplify : ℕ → ℕ → Weight
  budget : ℕ → ℕ → ℝ
  exit : Weight

variable {p : TierBudgets}

/-- Invariant before a doubling (or after all doublings). -/
def SpectralBudget.HeadAt (B : SpectralBudget p) (j : ℕ) (X : R3) (z : Pair) : Prop :=
  ∀ k, Bound (B.head j) .x X (z.get k) (p.b ^ (-101 : ℝ))

/-- Invariant after sorting in round $j$ then $i$ amplifications. -/
def SpectralBudget.AmpAt (B : SpectralBudget p) (j i : ℕ) (X : R3) (z : Pair) : Prop :=
  if i = p.modules then B.HeadAt (j + 1) X z else
    ∀ k, Bound (B.amplify j i) .x X (z.get k) (B.budget j i)

structure Account (Λ : Finset ℝ) (B : SpectralBudget p) : Prop where
  opening : Opening p Λ (B.head 0)

  -- For m reconstruction
  head_sieve {j} (hj : j ≤ p.rounds) {X z} (hz : B.HeadAt j X z) :
    Sieve p .x X z.m (OnCarrier p Λ j) (p.b ^ 10)
  amp_sieve {j i} (hj : j < p.rounds) (hi : i ≤ p.modules)
      {X z} (hz : B.AmpAt j i X z) :
    Sieve p .x X z.m (OnCarrier p Λ (j + 1)) (p.b ^ 10)

  -- Change weight at slide relabeling:
  -- harmless if multiplier small; otherwise use small sup too.
  final_nice : Nice p (B.head p.rounds)
  exit_nice : Nice p B.exit
  exit_cheaper : Cheaper B.exit (B.head p.rounds) 1
  exit_tiny {X} {f : R3 → R3}
      (h : ∀ t : ℝ, |t| ≤ 100 →
        Bound (B.head p.rounds) .x (X + t • unitVec 0) f (p.V ^ 2))
      (ht : ∀ t : ℝ, |t| ≤ 100 → ‖f (X + t • unitVec 0)‖ ≤ p.V ^ (-100 : ℝ)) :
    Bound B.exit .x X f 1

  -- Combine paid x and good y frequencies to pay any release weight.
  pay {X} {w} (hw : ReleasePrice p Λ w) {f : R3 → R3}
      (hx : ∀ Y ∈ Metric.closedBall X 100,
        Bound B.exit .x Y f (p.b ^ (-200 : ℝ)))
      (hy : ∀ Y ∈ Metric.closedBall X 100,
        ∀ v : Weight, Nice p v → Allows v (p.tierBudget 159995 * p.scrubB) →
        Bound v .y Y f (p.D ^ (-0.1 : ℝ))) :
    Bound w .xy X f (p.b ^ (-250 : ℝ))

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
