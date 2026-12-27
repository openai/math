module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Offset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Pairing


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real SharedCat P2

variable {ι : Type} [Fintype ι] {r : Round ι}

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

namespace Stage

variable (s : Stage r)

/-- Raw intensity, i.e. tilt center on the high cut, after zoom. -/
def intensity := s.σ / s.Λ * s.T

/-- Score threshold after zoom. -/
def threshold (z : ℝ) := s.σ / s.Λ * s.cut z

/-- Slightly raised threshold (after zoom). -/
def raised (z : ℝ) := s.σ / s.Λ * (s.cut z + r.δ^2 / s.T)

/-- Unit of tiny rank. -/
def τ := s.q / s.T^100

/-- Scores with the standard witness calibration. -/
structure Standard (F : Score X) : Prop where
  lo : 0 ≤ F
  hi : F ≤ Score.const 1
  trace : F.trace = r.W * s.m
  inner : F.inner F = r.W * s.σ^2

/-- Predicted score of an input on a high cut. -/
def pred (F f : Score X) : ℝ := F.inner f / (r.W * s.m)

end Stage

/-- Zoom a score from the Gaussian lift. -/
def Stage.zoom (s : Stage r) (G : Score X → Score Y) (f : Score X) : Score Y :=
  (G f).scale s.Δ⁻¹

/-- Score tolerance for prediction. -/
def Round.tol (r : Round ι) : ℝ := 1 / (r.N : ℝ)^2

namespace Stage

variable (s : Stage r)

/-- The high cut of a witness. -/
def hi (s : Stage r) (G : Score X → Score Y) (F : Score X) (z : ℝ) : Y :=
  (s.zoom G F).level (s.threshold z)

structure Tails (s : Stage r) (G : Score X → Score Y) : Prop where
  /-- Mass per witness. -/
  mass {F} (hF : s.Standard F) {z : ℝ} (hz : |z| ≤ log r.L) :
    size (s.hi G F z) ≤ s.q*r.L

  /-- Each high cut's average intensity has a good upper bound. -/
  degree {F} (hF : s.Standard F) {z : ℝ} (hz : |z| ≤ log r.L) :
    (G F).deg (s.hi G F z) / (√r.W * s.σ * s.T) ≤
      (1 + 1 / r.N) * size (s.hi G F z) + s.τ

  /-- Prediction ranks and lower-tail second moment. -/
  prediction {F} (hF : s.Standard F) {f : Score X}
      (lo : Score.const (-(r.N : ℝ)) ≤ f) (hi : f ≤ Score.const r.N) {z : ℝ} (hz : |z| ≤ log r.L) :
    dirDist (s.hi G F z) ((s.zoom G f).level (s.pred F f - r.tol)) ≤ s.τ ∧
    size (s.hi G F z ⊓ (s.zoom G f).level (s.pred F f + r.tol)) ≤ s.τ ∧
    (∫ x, (max (s.pred F f - x) 0)^2 ∂((s.zoom G f).restrict (s.hi G F z)).law) ≤
      s.τ + r.tol * size (s.hi G F z)

  /-- Raised level when off-grid lies almost inside the high cut of a
  close witness. -/
  cover {F F'} (hF : s.Standard F) (hF' : s.Standard F')
      (hc : r.W * s.σ^2 * (1 - r.spacing) ≤ F.inner F') {z : ℝ} (hz : |z| ≤ log r.L) :
    dirDist ((s.zoom G F).level (s.raised z)) (s.hi G F' z) ≤ s.τ

end Stage

attribute [irreducible] Round.tol Stage.τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
