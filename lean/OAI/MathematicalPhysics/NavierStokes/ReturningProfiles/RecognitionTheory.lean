module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Profiles
public import OAI.Analysis.VectorCalculus.PlanarTurns
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Event

/-!
# Recognition and axis exclusion

Two rigidity statements for §7:
* Proposition 7.2: compactness in the global rescaled norm identifies the singular
  time and site, with a quantitative envelope on a uniform terminal interval.
* Input to Lemma 7.4: continuous axisymmetry can't stabilize a pose.
-/

open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

@[expose] public section

open Set Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

class RecognitionTheory : Prop where
  recognize (P : ProfileClass) {f : E} {T : ℝ} {z : R3}
      (hT : 0 < T) (hl : ↑T ≤ life f)
      (hp : Tendsto (fun s => Metric.infDist (zoom s f T z) P.poses) atTop (𝓝 0)) :
    life f = T ∧ ∀ x, SingularSite T x (fun t => (S t f).bcf) ↔ x = z
  envelope (P : ProfileClass) {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∀ s₀ : ℝ, ∃ C > 0, ∃ τ ∈ Ioo (0 : ℝ) m, ∀ {f : E} {T : ℝ} {z : R3},
      m ≤ T → ↑T ≤ life f →
      (∀ s ≥ s₀, Metric.infDist (zoom s f T z) P.poses ≤ ε) →
      ∀ t ∈ Ioo (T - τ) T, ∀ x, ‖(S t f).bcf x‖ ≤
        C * (1 + 1 / (Real.sqrt (T - t) + ‖x - z‖))
  axis {y : E} (hy : IsReturning y) {a : R3} (ha : ‖a‖ = 1) :
    ¬∀ θ, rotate (ISynth.turnIso ha θ) y = y

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
