module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileClasses
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectrumTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.DensityTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.AnalyticEquations

/-!
# Tools for applying the tracking graph

* Relation to tracking bounds
* Observing the pair analytically, with dense derivative on launches
-/

open OAI.Analysis
open VectorCalculus
open scoped NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Filter Function Topology Spectral
open Real (exp)

/-!
## From tracking graph to tracking triples and back

Near the reference pair, zeros with pose second argument are tracking
launches with uniform constants. Conversely at a late observation of
a tracking launch, the pair (state, tracked pose at observation) has
small weighted-norm discrepancy, as needed for `TrackingGraph.converse`.

Also record the launch derivative of the equations.
-/

section

variable {γ : ℝ}

/-- Uniform conversion of `Shadows` into tracking at standard settings. -/
theorem shadows_tracks [SpaceTheory] (hγ : 0 < γ) (b : ℝ) :
    ∃ B, ∀ {x y}, IsReturning y → Shadows γ b x y → TracksWith B x (1/2, 0, y) := by
  obtain ⟨B, h⟩ := standardize_tracking (by norm_num : (0 : ℝ) < 1/2) 0 b hγ
  refine ⟨B, fun {x y} hy hw => h _ _ le_rfl hw.1 hy (fun s hs _ => ?_)⟩
  rw [zoom_centered hs, dist_eq_norm, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀' (Real.exp_pos _)]
  exact hw.2 _ hs

namespace TrackingGraph

variable {M : E →L[ℝ] E} {d : Split M .all} {P : ProfileClass} {y : E}
  (g : TrackingGraph P y d γ)

theorem launch_deriv :
    fderiv ℝ (fun x => g.eqns (x, y)) y = d.proj := by
  rw [partial_left g.analytic, g.deriv.fderiv]
  ext x
  simp

theorem onto :
    Surjective (fderiv ℝ (fun x => g.eqns (x, y)) y) := by
  rw [g.launch_deriv]
  exact fun z => ⟨z, d.proj_coe z⟩

theorem eventually_onto :
    ∀ᶠ p in 𝓝 (y, y), Surjective (fderiv ℝ (fun x => g.eqns (x, p.2)) p.1) :=
  Basin.eventually_surjective_partial g.analytic g.onto

/-- Graph membership ensures tracking with uniform constants. -/
theorem tracks [SpaceTheory] [FlowTheory] (hγ : 0 < γ) :
    ∃ B, ∀ᶠ p in 𝓝 (y, y), p.2 ∈ P.poses → g.eqns p = 0 → TracksWith B p.1 (1/2, 0, p.2) := by
  obtain ⟨B, ht⟩ := shadows_tracks hγ 1
  obtain ⟨C, -, hg⟩ := g.forward
  have hc : Continuous fun p : E × E => C * ‖d.Q (p.1 - p.2)‖ := by fun_prop
  have ev : ∀ᶠ p in 𝓝 (y, y), C * ‖d.Q (p.1 - p.2)‖ < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp))
  refine ⟨B, ?_⟩
  filter_upwards [hg, ev] with p hg hb hp he
  have hw := hg hp he
  exact ht (P.returning hp) ⟨hw.1, fun h hh => (hw.2 h hh).trans hb.le⟩

end TrackingGraph

variable [SpaceTheory] [FlowTheory]

theorem TracksWith.shadows {B b s : ℝ} {x : E} {a : Settings} (ht : TracksWith B x a)
    (hs : B ≤ s) (hγ : γ ≤ 1 / B) (hb : B * exp (-s / B) ≤ b) :
    Shadows γ b (zoom s x a.1 a.2.1) (F s a.2.2) := by
  have hp := ht.starts s hs
  have hl := ht.tracks.zoom_lt_life
  refine ⟨all_regular_iff.mp (fun h hh => (regular_zoom _ hp (hl s) hh).mpr (hl _)),
    fun h hh => ?_⟩
  rw [← zoom_add hp hh, ← ht.pose.F_add, ← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (ht.bound (s+h) (hs.trans (le_add_of_nonneg_right hh)))
    (Real.exp_pos _).le).trans (le_trans ?_ hb)
  rw [mul_left_comm, ← Real.exp_add]
  have hB := zero_lt_one.trans_le ht.one_le
  gcongr
  linear_combination h * hγ

end

/-!
## Taking an observation

For 7.6–7.7 we evaluate the tracking graph equations on
`(zoom s f T z, F s pose)` at fixed observation scale time `s`. Use
orbit coordinates for the **observed** pose. The pair depends
analytically on launch and settings (at positive regular times);
the first component depends on H launch with dense derivative.
-/

namespace Basin

open FlowTheory

/-- Settings in coordinates. -/
abbrev Coords (P : ProfileClass) := ℝ × R3 × P.Model

theorem finrank_coords (P : ProfileClass) :
    Module.finrank ℝ (Coords P) = 4 + P.b := by
  rw [Module.finrank_prod, Module.finrank_prod, P.finrank_model]
  simp [R3, VectorCalculus.V]
  omega

def sample (P : ProfileClass) (s : ℝ) (y : E) (p : E × Coords P) : E × E :=
  (zoom s p.1 p.2.1 p.2.2.1, P.orbit y p.2.2.2)

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem analytic_sample [FlowTheory] {P : ProfileClass} {m : Coords P} {s : ℝ} {x y : E}
    (ht : 0 < m.1 - exp (-s)^2/2)
    (hl : ((m.1 - exp (-s)^2/2 : ℝ) : EReal) < life x)
    (ha : AnalyticAt ℝ (P.orbit y) m.2.2) :
    AnalyticAt ℝ (sample P s y) (x, m) := by
  let erase (p : E × Coords P) := (p.1, p.2.1, p.2.2.1)
  have he : AnalyticAt ℝ erase (x, m) := by unfold erase; fun_prop
  have h : AnalyticAt ℝ (fun p : E × Coords P => p.2.2.2) (x, m) := by fun_prop
  exact ((analyticAt_zoom m.2.1 ht hl).comp_of_eq he rfl).prod (ha.comp_of_eq h rfl)

/-- Spatial part of a restart. -/
def frame (z : R3) (r : ℝ) := (dilate r).comp (translate z)

theorem frame_onto [SpaceTheory] (z : R3) {r : ℝ} (hr : 0 < r) :
    Surjective (frame z r) :=
  (dilate_bijective hr.ne').2.comp (translate_bijective z).2

variable [FlowTheory]

theorem restart_zero (z : R3) (r : ℝ) : restart 0 z r = frame z r := by
  funext f
  rw [restart, S_zero]
  rfl

theorem analytic_restart {x : E} {t : ℝ} (hl : (t : EReal) < life x) (z : R3) (r : ℝ) :
    AnalyticAt ℝ (restart t z r) x :=
  ((frame z r).analyticAt _).comp (analytic_S hl)

theorem dense_restart [SpaceTheory] [DenseTheory] {f : H} {t r : ℝ}
    (ht : 0 < t) (hl : (t : EReal) < life (incl f)) (z : R3) (hr : 0 < r) :
    DenseRange (fderiv ℝ (restart t z r ∘ incl) f) := by
  have hs := ((analytic_S hl).comp (incl.analyticAt _)).differentiableAt
  change DenseRange (fderiv ℝ (frame z r ∘ S t ∘ incl) _)
  rw [((frame z r).hasFDerivAt.comp f hs.hasFDerivAt).fderiv]
  exact (frame_onto z hr).denseRange.comp (DenseTheory.dense_fderiv ht hl)
    (frame z r).continuous

end Basin
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
