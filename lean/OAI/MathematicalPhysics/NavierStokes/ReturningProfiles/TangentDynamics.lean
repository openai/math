module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectralCounts
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Split

/-!
# Tangent dynamics (Paper V, Lemma 7.4)

`eventVec y` is differentiation with respect to physical time and
space at the pose (ancient slice at −1/2). `P.poseVec y` is differentiation
with respect to pose coordinates.

We give the exact tangent dynamics for any scale-time step followed
by any orthogonal transformation (using `monodromy` and `closedReturn`
not just on returns). Expansion rates: 2 for time, 1 for space;
neutral pose directions. Quantified in these independent coordinates,
which vary continuously across poses.

Hence N₊ ≥ 4 and N ≥ N₊ + pose dimension.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Function
open Real (exp)

/-- Translate a pose in time and space along its physical ancient
trajectory. Positive offsets correspond to *negative* shifts in
deadline and site. -/
def nudge (y : E) (a : ℝ × R3) : E :=
  slice (1/2 - a.1, -a.2, y)

/-- Time and translation generators. -/
def eventVec (y : E) : ℝ × R3 →L[ℝ] E :=
  fderiv ℝ (nudge y) 0

/-- Tangent directions to pose manifold. -/
def ProfileClass.poseVec (P : ProfileClass) (y : E) : P.Model →L[ℝ] E :=
  fderiv ℝ (P.orbit y) 0

/-- Paper V, Lemma 7.4 (dynamics). -/
class TangentDynamics : Prop where
  nudge_analytic {P : ProfileClass} {y} : y ∈ P.poses → AnalyticAt ℝ (nudge y) 0
  continuous_event (P : ProfileClass) : ContinuousOn eventVec P.poses
  continuous_pose (P : ProfileClass) : ContinuousOn P.poseVec P.poses
  independent {P : ProfileClass} {y} : y ∈ P.poses →
    Injective (fun a : (ℝ × R3) × P.Model => eventVec y a.1 - P.poseVec y a.2)
  expanding {P : ProfileClass} {y} : y ∈ P.poses → ∀ D ≥ 0, ∀ g,
    ∀ a, monodromy y D g (eventVec y a) =
      eventVec (closedReturn D g y) (exp (2 * D) * a.1, exp D • g⁻¹ a.2)
  neutral {P : ProfileClass} {y} : y ∈ P.poses → ∀ D ≥ 0, ∀ g,
    ∀ x, monodromy y D g (P.poseVec y x) =
      P.poseVec (closedReturn D g y) (O3.det (g⁻¹) • g⁻¹ x.1, x.2)
  Nplus_bound (P : ProfileClass) : 4 ≤ P.Nplus
  N_bound (P : ProfileClass) : P.Nplus + P.b ≤ P.N
  /-- Application: injectivity needed for implicit-function fitting
  after one unit of scale time (Lemma 7.6). -/
  injective_fit {P : ProfileClass} {y} : y ∈ P.poses →
    ∀ {D g}, Returns (F 1 y) D g →
    ∀ d : Spectral.Split (monodromy (F 1 y) D g) .all,
    Injective fun b : ℝ × R3 × P.Model => d.proj (
      fderiv ℝ (fun a : ℝ × R3 × P.Model => zoom 1 y a.1 a.2.1) (1/2, 0, 0) b -
      fderiv ℝ (fun a : ℝ × R3 × P.Model => P.orbit (F 1 y) a.2.2) (1/2, 0, 0) b)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
