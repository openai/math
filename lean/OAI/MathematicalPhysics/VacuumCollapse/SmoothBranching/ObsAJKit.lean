module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.StationStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.ShootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsAJ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.FinishAPI

/-!
# Workspace interface: Jacobi readings and both emitting clocks

The calibration assertion `AJInputs f s p g₀ gi` says: in any workspace containing
the indicated contracting chamber and having the tip-or-regular-end alternative,
there are emitters exhibiting both the earlier chamber conclusions and the Jacobi
and clock estimates here. See `Emitter/AJ` for deriving it from station tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Topology World

namespace World.Workspace

/-- A finite future parameter end on a null geodesic in `M` must be at the
tip unless the geodesic can continue through the parameter end in `w.P`. -/
def ExitAJ (w : Workspace) (M : Set w.N) : Prop :=
  ∀ p L, w.g.FinalNull M p L → w.g.Lives w.P p L ∨ w.Tip (w.g.pos M p) (𝓝[<] L)

/-- Calendar of emission at remaining parameter `s`. -/
def emitTime (w : Workspace) (γ : ℝ → Tangent w.N) (s : ℝ) :=
  w.τ (γ (-s)).base

/-- Spatial position and direction at emission, in I coordinates. -/
def emitState (w : Workspace) (γ : ℝ → Tangent w.N) (s : ℝ) : Slope.Z :=
  Slope.state (w.ic (γ (-s)).base) ((γ (-s)).coord w.N w.ic)

end World.Workspace

namespace Emitter.Station
open Slope

/-- Distinguish the station ray by its affine speed ratio. -/
def MarksRed {p : Profile} (s : Station p) : Prop :=
  ∀ z, Stays s.g 0 z p.P p.D → s.step z = z → b s.g 0 z = 0 →
    theta s.g 0 z p.P = s.θ → z = s.z

end Emitter.Station

namespace Obs

/-- Inputs for using this geodesic as an emitter (at late points).
Note the speed bound concerns **velocity in affine parameter**. -/
structure Tracker (w : Workspace) (p : Emitter.Profile) (M : Set w.N)
    (γ : ℝ → Tangent w.N) : Prop where
  geo : ∃ a < 0, w.g.GeoOn γ (Ioo a 0)
  causal : ∀ᶠ s in 𝓝[>] (0 : ℝ), w.g.IsCausal (γ (-s))
  ne : ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ (-s)).vec ≠ 0
  mem : ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ (-s)).base ∈ M
  tip : w.Tip (fun t => (γ t).base) (𝓝[<] 0)
  samples : Emitter.Samples p w.ic γ
  inner : ∃ δ > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
    rad (sp (w.ic (γ (-s)).base)) ≤ rim - δ
  speed : ∃ C > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
    s * (γ (-s)).coord w.N w.ic 0 ∈ Icc C⁻¹ C
  vel : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
    s * ‖(γ (-s)).coord w.N w.ic‖ ≤ C

structure TrackerPair (w : Workspace) (p : Emitter.Profile) (M : Set w.N)
    (γ : Bool → ℝ → Tangent w.N) : Prop where
  tracker (i) : Tracker w p M (γ i)
  twin : Twin p.d (fun i => w.emitTime (γ i))
  /-- Along both final tails, at the same chamber time, the timelike
  emitter approaches the lightlike even in direction. -/
  approach : ∃ σ : Bool → ℝ → ℝ,
    (∀ i, map (σ i) atTop = 𝓝[>] 0 ∧ ∀ᶠ t in atTop, w.emitTime (γ i) (σ i t) = t) ∧
    Tendsto (fun t => w.emitState (γ true) (σ true t) - w.emitState (γ false) (σ false t))
      atTop (𝓝 0)

/-- Reparameterize just the second (timelike) geodesic. -/
def pair {N : Mfd 4} (γ : Bool → ℝ → Tangent N) (c : ℝ) :
    Bool → ℝ → Tangent N
  | false => γ false
  | true => fun t => c • γ true (c * t)

@[simp] theorem pair_one {N : Mfd 4} (γ : Bool → ℝ → Tangent N) : pair γ 1 = γ := by
  funext i t
  cases i <;> simp [pair]

/-- Spatial covector in chamber coordinates. Its norm measures frequency there. -/
def spatialCov (w : Workspace) (p : Tangent w.N) : V 3 :=
  sp (Matrix.mulVec ((w.g.inChart w.ic).mat (w.ic p.base)) (p.coord w.N w.ic))

/-- Provenance of both factors in the Jacobi maximum formula.

The emitter has spatial photon covector decay rate κ in cylinder coordinates. There
is a limiting station, with angular dynamics as in `Tangential`: smaller expansion
rate at red equal to κ times the script limit. In cylinder coordinates the emitter
actually tracks that red station ray (see in particular `Tracks.track`). -/
structure IOrigin (f : Firmware) (scr : Script) (p : Emitter.Profile) (g₀ gi : Emitter.MatField)
    (w : Workspace) (γ : ℝ → Tangent w.N) : Prop where
  cov : Tendsto (fun t => Real.log ‖spatialCov w (γ (-t))‖ / w.emitTime γ t)
    (𝓝[>] (0 : ℝ)) (𝓝 (-(f.κ : ℝ)))
  orbit : ∃ s : Emitter.Station p, s.g = g₀ ∧ s.MarksRed ∧
    Emitter.Good p s gi ∧ s.Curvature true ∧
    Emitter.Tangential s.g s.z f.period f.κ scr.lim ∧ ∃ T : Emitter.Track,
      Emitter.Tracks p s gi false T ∧ ∀ t ∈ T.dom,
        (γ (T.param t)).base ∈ w.ic.source ∧
        w.ic (γ (T.param t)).base = T.pos t ∧
        (γ (T.param t)).coord w.N w.ic = T.vel t

lemma IOrigin.engine {f scr p g₀ gi w γ} (h : IOrigin f scr p g₀ gi w γ) :
    Emitter.EngineI p gi true := by
  obtain ⟨s, _, _, good, curvature, _⟩ := h.orbit
  exact ⟨s, good, curvature⟩

/-- Jacobi and clock conclusion guaranteed by the calibrated chamber metric `gi`. -/
def AJInputs (f : Firmware) (scr : Script) (p : Emitter.Profile) (g₀ gi : Emitter.MatField) : Prop :=
  ∀ (w : Workspace) (M : Set w.N),
    w.Frame → IsOpen M → M ⊆ w.P → w.I ⊆ M →
    BoxMatchGerm w.g w.ic iCoords gi →
    w.ExitAJ M →
    ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
      (∀ i, w.Chip p M true i (a i) (γ i)) ∧
      Jacobi f scr w.g M (a false) (γ false) ∧
      (∀ c : ℝ, 0 < c → TrackerPair w p M (pair γ c)) ∧
      IOrigin f scr p g₀ gi w (γ false)

/-! ## Flat-specific workspace results

For using `AJInputs`, we supply `ExitAJ` from pre-region hypotheses.
For effectivity, we back-propagate the ray to the initial surface. -/

/-- Launch of the late part of a null emitter from the initial surface within the
contracting chamber, in phase-space form. -/
structure RunsRed (w : Workspace) (M : Set w.N) (γ : ℝ → Tangent w.N)
    (p : Tangent w.N) (L : ℝ) : Prop where
  finalNull : w.g.FinalNull M p L
  incomplete : ¬w.g.Lives M p L
  same : w.g.SameTail M p L γ
  stays : ∀ t ∈ Ico 0 L, w.g.pos M p t ∈ w.I
  vel : ∃ C : ℝ, ∀ t ∈ Ico 0 L, (L - t) * ‖(w.g.flow M p t).coord w.N w.ic‖ ≤ C

class FlatAJ : Prop where
  exit {w : Workspace} {B : Set w.N} {F : Sky w.N} :
    w.Good → w.Pre B → F.Ok w.g w.h w.P w.D → w.ExitAJ (B ∩ w.P)
  launch {w : Workspace} {M : Set w.N} {p : Emitter.Profile} {γ : ℝ → Tangent w.N} {a : ℝ} :
    w.Good → M ⊆ w.P → w.g.MG M w.σ → w.Chip p M true false a γ → Tracker w p M γ →
    ∃ q : Tangent w.N, q.base ∈ range w.σ ∧ ∀ c : ℝ, 0 < c → ∃ L, RunsRed w M γ (c • q) L

end Obs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
