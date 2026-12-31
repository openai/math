module

public import OAI.Analysis.Fourier.WeightedSobolev.Definition
public import OAI.Analysis.VectorCalculus.DistributionalDivergence
public import OAI.Analysis.LorentzSpace.WeakThree


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.LorentzSpace
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set _root_.MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace LerayHopf
open scoped FastVector FastLp FastSob

/-! ## Solutions -/

abbrev H0 := Sobolev 0 R3
abbrev H1 := Sobolev 1 R3
abbrev H3 := Sobolev 3 R3

abbrev toH0 {k : ℕ} : Sobolev k R3 →L[ℝ] H0 := HartleySpace.toWeight (.polynomial 0)
abbrev toH1 : H3 →L[ℝ] H1 := HartleySpace.toWeight (.polynomial 1)

/-- Sobolev gradient squared norm. -/
def gradSq (v : H1) : ℝ := ∑ i, ‖HartleySpace.partialDeriv (.polynomial 0) i v‖ ^ 2

def gradNorm (v : H1) : ℝ := Real.sqrt (gradSq v)

/-- Unique H¹ lift when there is one, zero otherwise. -/
def liftH1 (f : H0) : H1 := HartleySpace.realizing (toH0 · = f)

def diss (f : H0) : ℝ := gradSq (liftH1 f)

def CanRestart (ν : ℝ) (u : ℝ → H0) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ t ≥ s, ‖u t‖ ^ 2 + 2 * ν * (∫ r in s..t, diss (u r)) ≤ ‖u s‖ ^ 2

/-- Pairing of the evolution right hand side with a solenoidal test;
use `c = 1` (Navier–Stokes) or `0` (heat approximation step). -/
def weakRhs (ν c : ℝ) (v : H0) (φ : H3) : ℝ :=
  ν * ⟪v, HartleySpace.coordLaplacian (.polynomial 0) φ⟫ + c *
    ∑ i, ∫ x, v x i * ⟪v x, partialDeriv i φ x⟫

/-- Global weak energy solution from `f`. Weak continuity at every time.
Energy inequality at zero.
PDE integrated from zero against compact smooth solenoidal spatial tests.
No claim/use of suitability. No conditions at negative times. -/
structure EnergySolution (ν : ℝ) (f : H0) (u : ℝ → H0) : Prop where
  pos : 0 < ν
  init : u 0 = f
  sol : ∀ t, 0 ≤ t → Solenoidal (u t)
  weak : ∀ g, ContinuousOn (fun t => ⟪u t, g⟫) (Ici 0)
  lifted : ∀ᵐ t ∂(volume.restrict (Ioi 0)), toH0 (liftH1 (u t)) = u t
  int_diss : ∀ t ≥ 0, IntervalIntegrable (fun r => diss (u r)) volume 0 t
  energy : CanRestart ν u 0
  pde (φ : H3) (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ) (sol : Solenoidal φ) :
    ∀ t ≥ 0, ⟪u t, toH0 φ⟫ - ⟪f, toH0 φ⟫ = ∫ s in 0..t, weakRhs ν 1 (u s) φ

/-- Leray–Hopf solution. Here including the strong energy inequality:
we may restart at a.e. time. -/
structure IsSolution (ν : ℝ) (f : H0) (u : ℝ → H0) : Prop extends EnergySolution ν f u where
  ae_restart : ∀ᵐ t ∂(volume.restrict (Ioi 0)), CanRestart ν u t

/-! ## Tolerance predicate for placement -/

def Near (f : H0) (δ : ℝ) : Prop :=
  ∃ (low : H1) (hi w : H0), f = toH0 low + hi + w ∧ gradNorm low ≤ δ ∧
    ‖hi‖ ≤ δ ∧ WeakThree w δ

end LerayHopf

end

end OAI.MathematicalPhysics.NavierStokes
