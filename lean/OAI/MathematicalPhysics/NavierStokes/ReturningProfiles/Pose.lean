module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Profiles
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.RotationExponential

/-!
# Pose geometry (Paper V, Lemma 7.4)

We express "analytic embedded manifold of dimension b" directly by
charts in normed spaces. Our charts at y are group exponentials acting
on y; inverse charts include ambient extensions analytic at y.

For the tangent dynamics see `Tangent`.
-/

open OAI.Analysis
open VectorCalculus
open scoped NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology

namespace ProfileClass

variable (P : ProfileClass)

open Classical in
/-- Moving classes have an extra coordinate, the shift of phase. -/
def phase : Submodule ℝ ℝ := if P.Moving then ⊤ else ⊥

/-- Coordinates about any pose. -/
abbrev Model := R3 × P.phase

theorem finrank_model : Module.finrank ℝ P.Model = P.b := by
  rw [Module.finrank_prod]
  unfold phase b
  by_cases h : P.Moving
  · rw [ite_eq_left h, ite_eq_left h]
    simp [R3, VectorCalculus.V]
  · rw [ite_eq_right h, ite_eq_right h]
    simp [R3, VectorCalculus.V]

end ProfileClass

namespace FastSpace
variable (P : ProfileClass)
fast_space ℝ P.Model
end FastSpace

namespace ProfileClass

variable (P : ProfileClass)

/-- Orbit chart about a pose. -/
def orbit (y : E) (x : P.Model) : E :=
  rotate (expRot x.1) (F (x.2 : ℝ) y)

/-- We pick extensions to E of the inverse chart germs on the pose set.
Uniform left-inverse radius; no joint regularity required off that set. -/
def coord : E → E → P.Model :=
  Classical.epsilon fun c =>
    (∀ y ∈ P.poses, AnalyticAt ℝ (c y) y) ∧
    ∃ r > 0, ∀ y ∈ P.poses, ∀ x, ‖x‖ < r → c y (P.orbit y x) = x

end ProfileClass

/-- Analytic embedded pose manifold and geometry of the action. -/
class PoseGeometry : Prop where
  orbit_zero {P : ProfileClass} {y} : y ∈ P.poses → P.orbit y 0 = y
  orbit_mem {P : ProfileClass} {y} : y ∈ P.poses → ∀ x, P.orbit y x ∈ P.poses
  orbit_analytic {P : ProfileClass} {y} : y ∈ P.poses → AnalyticAt ℝ (P.orbit y) 0
  coord_analytic {P : ProfileClass} {y} : y ∈ P.poses → AnalyticAt ℝ (P.coord y) y
  continuous_orbit (P : ProfileClass) :
    ContinuousOn (Function.uncurry P.orbit) (P.poses ×ˢ univ)
  charts (P : ProfileClass) :
    ∃ r > 0,
      (∀ y ∈ P.poses, ∀ x, ‖x‖ < r → P.coord y (P.orbit y x) = x) ∧
      (∀ y ∈ P.poses, ∀ z ∈ P.poses, dist y z < r → P.orbit y (P.coord y z) = z) ∧
      ContinuousOn (Function.uncurry P.coord)
        ((P.poses ×ˢ P.poses) ∩ {p | dist p.1 p.2 < r})
  F_orbit {P : ProfileClass} {y} : y ∈ P.poses → ∀ t x,
    F t (P.orbit y x) = P.orbit (F t y) x
  orbit_lip (P : ProfileClass) :
    ∃ C > 0, ∀ y ∈ P.poses, ∀ (Q : O3) t,
      dist (rotate Q (F t y)) y ≤ C * (dist Q 1 + |t|)
  poseDist_lip (P : ProfileClass) :
    ∃ C > 0, ∀ y ∈ P.poses, ∀ z ∈ P.poses, poseDist y z ≤ C * dist y z
  finite_stabilizer {P : ProfileClass} {y} : y ∈ P.poses →
    Set.Finite {Q : O3 | rotate Q y = y}
  periods {P : ProfileClass} {y} : y ∈ P.poses → P.Moving →
    ∃ d > 0, ∀ t, (∃ Q, O3.det Q = 1 ∧ F t y = rotate Q y) ↔ t ∈ AddSubgroup.zmultiples d
  rigid {P : ProfileClass} {y} : y ∈ P.poses → ¬ P.Moving →
    ∃ a : R3, ∀ t, F t y = rotate (expRot (t • a)) y

namespace PoseGeometry

variable [PoseGeometry] {P : ProfileClass} {y : E}

theorem coord_orbit (hy : y ∈ P.poses) :
    ∀ᶠ x in 𝓝 0, P.coord y (P.orbit y x) = x := by
  obtain ⟨r, hr, h, -⟩ := charts P
  filter_upwards [Metric.ball_mem_nhds (0 : P.Model) hr] with x hx
  exact h y hy x (mem_ball_zero_iff.mp hx)

theorem orbit_coord (hy : y ∈ P.poses) :
    ∀ᶠ z in 𝓝[P.poses] y, P.orbit y (P.coord y z) = z := by
  obtain ⟨r, hr, -, h, -⟩ := charts P
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hr),
    self_mem_nhdsWithin] with z hz hz'
  exact h y hy z hz' (Metric.mem_ball'.mp hz)

theorem coord_self (hy : y ∈ P.poses) : P.coord y y = 0 := by
  simpa only [orbit_zero hy] using (coord_orbit hy).self_of_nhds

/-- The shift restricted to the pose set is smooth (analytic local extension). -/
theorem shift (hy : y ∈ P.poses) {t} (ht : F t y ∈ P.poses) :
    ∃ f : E → E, AnalyticAt ℝ f y ∧ F t =ᶠ[𝓝[P.poses] y] f := by
  refine ⟨P.orbit (F t y) ∘ P.coord y, ?_, ?_⟩
  · have h : AnalyticAt ℝ (P.orbit (F t y)) (P.coord y y) :=
      (coord_self hy).symm ▸ orbit_analytic ht
    exact h.comp (coord_analytic hy)
  · filter_upwards [orbit_coord hy] with z hz
    rw [Function.comp_apply, ← F_orbit hy, hz]

/-- Shift preserves chart coordinates. -/
theorem coord_F (hy : y ∈ P.poses) {t} (ht : F t y ∈ P.poses) :
    ∀ᶠ z in 𝓝[P.poses] y, P.coord (F t y) (F t z) = P.coord y z := by
  have h : Tendsto (P.coord y) (𝓝[P.poses] y) (𝓝 0) :=
    coord_self hy ▸ (coord_analytic hy).continuousAt.continuousWithinAt
  filter_upwards [orbit_coord hy, h.eventually (coord_orbit ht)] with z hz hz'
  rwa [← F_orbit hy, hz] at hz'

end PoseGeometry

theorem ProfileClass.settingsError_le [PoseGeometry] (P : ProfileClass) :
    ∃ C > 0, ∀ a ∈ P.settings, ∀ b ∈ P.settings, settingsError a b ≤ C * dist a b := by
  obtain ⟨C, hC, h⟩ := PoseGeometry.poseDist_lip P
  refine ⟨2 + C, by positivity, fun a ha b hb => ?_⟩
  rw [settingsError, Prod.dist_eq (x := a), Prod.dist_eq, add_mul, two_mul]
  apply add_le_add (add_le_add (le_max_left ..)
    (le_max_of_le_right (le_max_left ..)))
  exact (h _ ha.2.2 _ hb.2.2).trans (mul_le_mul_of_nonneg_left
    (le_max_of_le_right (le_max_right ..)) hC.le)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
