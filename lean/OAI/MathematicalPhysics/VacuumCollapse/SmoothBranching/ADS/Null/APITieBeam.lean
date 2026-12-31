module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieSource
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieStir

/-!
# Deformation estimates on tie kernels

ADS Xflat.5; compare the discussion of commutation in Y setup.

The kernel without chart bumps is `tieBeam`; it is parametrized by
the solder, the chart-frequency to frame-frequency transformation,
and the two displacements, among others. In `tieBeamLow` we only
transform the exchange frequency; the high covector `π` is passed as is.
This can be the actual direction of a source on a ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra RM Years Action Matrix
open scoped Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

section
variable [TieSym]

def tieBeamLow (q : S3) (e : Mat 4 4) (a : ℝ) (D : Mat 4 4)
    (k : ℝ) (π d : V 4) : Ix.State → ℂ :=
  vibrate d fun η =>
    let ξ := D *ᵥ η
    wideRing (k⁻¹ • ξ) • response q e a ξ π

def tieBeam (q : S3) (e : Mat 4 4) (a : ℝ) (D : Mat 4 4)
    (k p : ℝ) (d d' : V 4) (i : Ix.State) : Matrix Ix.State Ix.State ℂ :=
  vibrate d' fun ν =>
    let π := D *ᵥ ν
    wideRing (p⁻¹ • π) • tieBeamLow q e a D k π d i • rayGram q e π

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure BeamFrame (b : Budget) (q : Hy (E → S3))
    (e D : Hy (E → Mat 4 4)) : Prop where
  near_id : ‖e 0 - 1‖ ≺ 1
  frame : ‖D 0‖ ≲ 1
  det : (D 0).det ≐ 1
  q_jet : CapJet b 1 (fun v => (q v).1)
  e_jet : CapJet b 1 e
  D_jet : CapJet b 1 D

/-- A high covector undergoing the same deformation (up to scaling
and aperture) as given by `L` on chart frequencies. -/
def TracksAxis (b : Budget) (a : Hy ℝ)
    (L D : Hy (E → Mat 4 4)) (π : Hy (E → V 4)) : Prop :=
  Ev (π 0 ≠ 0) ∧
  ∃ r : Hy (E → ℝ), Ev (r 0 = 1) ∧ CapJet b 1 r ∧
    CapJet b (a * ‖π 0‖)
      (fun v => π v - r v • ((D v * L v * (D 0)⁻¹) *ᵥ π 0))

def BeamPath (b : Budget) (x : Hy (E → ESU)) : Prop :=
  CapJet b 1 (fun v => ((x v).1 - (x 0).1, (x v).2.1))

end

/-- In the chart's working cube. -/
def OnDeck [Period] (c : Patch) (x : ESU) : Prop :=
  c.valid x ∧ ‖c.focus x‖ ≤ 0.25

class BeamAPI [TieSym] : Prop where
  low_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {b : Budget} {k a : Hy ℝ} (h : CapScales k a)
      {L : Hy (E → Mat 4 4)} {d : Hy (E → V 4)} (hd : Tight b k L d)
      {q : Hy (E → S3)} {e D : Hy (E → Mat 4 4)} (hf : BeamFrame b q e D)
      {π : Hy (E → V 4)} (hp : TracksAxis b a L D π)
      (N : ℕ) :
    CapJet b (k ^ 3 / (1 + k * a * ‖d 0‖) ^ N)
      (fun v => tieBeamLow (q v) (e v) a (D v) k (π v) (d v))
  beam_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {b : Budget} {k p a : Hy ℝ} (h : CapScales k a) (hp : CapScales p a)
      {L : Hy (E → Mat 4 4)} {d d' : Hy (E → V 4)}
      (hd : Tight b k L d) (hd' : Tight b p L d')
      {q : Hy (E → S3)} {e D : Hy (E → Mat 4 4)} (hf : BeamFrame b q e D)
      (N : ℕ) :
    CapJet b (k ^ 3 * p ^ 4 / (1 + k * a * ‖d 0‖ + p * a * ‖d' 0‖) ^ N)
      (fun v => tieBeam (q v) (e v) a (D v) k p (d v) (d' v))
  symmetry {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1) :
    Ev (∀ (q : S3) (D : Mat 4 4) (a k p : ℝ), a ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ (d d' : V 4),
      (∀ π : V 4, π ≠ 0 →
        star (tieBeamLow q e a D k π d) = tieBeamLow q e a D k π d ∧
        ∀ t : ℝ, t ≠ 0 →
          tieBeamLow q e a D k (t • π) d = tieBeamLow q e a D k π d) ∧
      (∀ i j l, conj (tieBeam q e a D k p d d' i j l) = tieBeam q e a D k p d d' i j l))

  bridge_eq [Period] (s k e x y π) :
    bridge s k e x y π =
      (s.curtain x * s.curtain y) •
      tieBeamLow y.2 e (s.aperture k) (s.chart.freq (s.chart.focus y)) k π
        (s.chart.focus x - s.chart.focus y)
  kernel_eq [Request] [Design] [Moment] [Horizon] [StagePt] (s k p x y z) :
    tieKernel s k p x y z =
      ((s.curtain y * s.curtain z) * (s.weight y * smoothSign k y) *
        (s.curtain x * s.curtain y)) •
      tieBeam y.2 (bothSolder pump y) (s.aperture k) (s.chart.freq (s.chart.focus y)) k p
        (s.chart.focus x - s.chart.focus y) (s.chart.focus y - s.chart.focus z)

/-- Ambient lift of `bridge`. -/
def liftBridge [Period] [TieSym] (s : Tile) (k : ℝ)
    (z : (ℝ × V 4) × (ℝ × V 4) × Mat 4 4 × V 4) :=
  bridge s k z.2.2.1 (z.1.1, sph.toSph z.1.2) (z.2.1.1, sph.toSph z.2.1.2) z.2.2.2

open scoped ContDiff

/-- In physical coordinates. Chart hypotheses are only needed when
the deformation starts in the working cube. -/
class PhysicalBeamAPI [Request] [Design] [Scene] [Stage] [TieSym] : Prop where
  bridge_smooth (s : Hy Tile)
      {k : Hy ℝ} (h : CapScales k (s.aperture k))
      {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1) :
    Ev (∀ (x y : ESU) (π : V 4), π ≠ 0 →
      ContDiffAt ℝ ∞ (liftBridge s k) ((x.1, x.2.1), (y.1, y.2.1), e, π))

  bridge_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {b : Budget} (s : Hy Tile)
      {k : Hy ℝ} (h : CapScales k (s.aperture k))
      {x y : Hy (E → ESU)} (hx : BeamPath b x) (hy : BeamPath b y)
      {e : Hy (E → Mat 4 4)} (he : ‖e 0 - 1‖ ≺ 1) (hej : CapJet b 1 e)
      {π : Hy (E → V 4)}
      (hd : Ev (OnDeck s.chart (x 0) ∧ OnDeck s.chart (y 0)) →
        ∃ L : Hy (E → Mat 4 4),
          Tight b k L (fun v => s.chart.focus (x v) - s.chart.focus (y v)) ∧
          TracksAxis b (s.aperture k) L (fun v => s.chart.freq (s.chart.focus (y v))) π)
      (N : ℕ) :
    CapJet b (k ^ 3 / (1 + k * s.aperture k * cdist (x 0) (y 0)) ^ N)
      (fun v => bridge s k (e v) (x v) (y v) (π v))

  kernel_jet [Span] {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {b : Budget} (s : Hy Tile)
      {k p : Hy ℝ} (h : CapScales k (s.aperture k)) (hp : CapScales p (s.aperture k))
      {x y z : Hy (E → ESU)} (hx : BeamPath b x) (hy : BeamPath b y) (hz : BeamPath b z)
      (hw : CapJet b 1 (fun v => s.weight (y v) * smoothSign k (y v)))
      (hd : Ev (OnDeck s.chart (x 0) ∧ OnDeck s.chart (y 0) ∧ OnDeck s.chart (z 0)) →
        ∃ L : Hy (E → Mat 4 4),
          Tight b k L (fun v => s.chart.focus (x v) - s.chart.focus (y v)) ∧
          Tight b p L (fun v => s.chart.focus (y v) - s.chart.focus (z v)))
      (N : ℕ) :
    CapJet b (k ^ 3 * p ^ 4 /
      (1 + k * s.aperture k * cdist (x 0) (y 0) + p * s.aperture k * cdist (y 0) (z 0)) ^ N)
      (fun v => tieKernel s k p (x v) (y v) (z v))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
