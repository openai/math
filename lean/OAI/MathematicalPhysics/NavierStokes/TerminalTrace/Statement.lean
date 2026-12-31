module

public import OAI.Analysis.LorentzSpace.WeakThree
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
public import OAI.Analysis.VectorCalculus.DistributionalDivergence
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Event


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.LorentzSpace
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped ENNReal Real Topology

namespace TerminalTrace
open scoped FastVector FastLp FastSob

/-- Member of the H³ family with common bound B. -/
structure Sample (ν B : ℝ) where
  data : Sobolev 3 R3
  T : ℝ
  z : R3
  norm_le : ‖data‖ ≤ B
  sol : Solenoidal data
  life : SobolevSolution.lifespan ν 1 data = T
  env : Envelope B T z (fun t => SobolevSolution.solution ν 1 data t)

variable {ν B : ℝ}

def Sample.vel (s : Sample ν B) (t : ℝ) : R3 → R3 :=
  SobolevSolution.solution ν 1 s.data t

def Sample.l2 (s : Sample ν B) (t : ℝ) : Leb 2 R3 :=
  (SobolevSolution.solution ν 1 s.data t).toL2

/-- Logarithmic growth constants. The threshold K is independent of q. -/
structure Bounds where
  K : ℝ
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  gt_one : 1 < K
  lo_pos : ∀ q, 1 ≤ q → 0 < lo q
  hi_pos : ∀ q, 1 ≤ q → 0 < hi q

/-- L^{3,q} size to power q comparable to log(R/r). -/
def Bounds.logGrowth (C : Bounds) (u : R3 → R3) (A : Set R3) (r R : ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q →
    ENNReal.ofReal (C.lo q * Real.log (R / r)) ≤ Lorentz.mass u A q ∧
    Lorentz.mass u A q ≤ ENNReal.ofReal (C.hi q * Real.log (R / r))

def LogEstimates (ν B : ℝ) (C : Bounds) : Prop :=
  ∀ s : Sample ν B, ∀ t ∈ Ico 0 s.T, WeakThree (s.vel t) C.K ∧
    (∀ R : ℝ, C.K * √(s.T - t) ≤ R → R ≤ 1 →
      C.logGrowth (s.vel t) (Metric.ball s.z R) (√(s.T - t)) R) ∧
    (C.K * √(s.T - t) ≤ 1 → C.logGrowth (s.vel t) univ (√(s.T - t)) 1)

/-- Sharp critical growth rate.
Global estimate stated with log(1/√h) (log(1/h) is twice this). -/
def LogResult : Prop :=
  ∀ ν B : ℝ, 0 < ν → 0 < B → ∃ C, LogEstimates ν B C

def annulus (z : R3) (r R : ℝ) : Set R3 :=
  {x | r < dist x z ∧ dist x z < R}

/-- The terminal trace with two-sided bounds for convergence and local energy,
and logarithmic growth on annuli. -/
def TraceResult : Prop :=
  ∀ ν B : ℝ, 0 < ν → 0 < B →
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L : Bounds,
    ∀ s : Sample ν B, ∃ v : Leb 2 R3, Solenoidal v ∧
      (∀ t ∈ Ico 0 s.T,
        ‖s.l2 t - v‖ ∈ Icc (c * (s.T - t) ^ (1 / 4 : ℝ)) (C * (s.T - t) ^ (1 / 4 : ℝ))) ∧
      (∀ R ∈ Ioc (0 : ℝ) 1,
        (∫ x in Metric.ball s.z R, ‖v x‖ ^ 2) ∈ Icc (c * R) (C * R)) ∧
      (∀ r R : ℝ, 0 < r → L.K * r ≤ R → R ≤ 1 →
        L.logGrowth v (annulus s.z r R) r R)

end TerminalTrace

end

end OAI.MathematicalPhysics.NavierStokes
