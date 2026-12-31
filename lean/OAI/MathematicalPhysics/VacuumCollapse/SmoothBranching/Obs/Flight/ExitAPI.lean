module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.Pre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalPassage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline

/-!
# Final leg of a flight

First arrivals (observer or sky) and bounded frequency cost on the final
fixed portion of the passage: interface for the first-light analysis,
including analogous wall readouts.

Here B is the predictable set with its boundary at infinity (but *before*
its horizon); M its physical part. We assume the causal geometry
and the sky-arrival framework (`Settings`, also supplied for the ordinary
null-infinity receivers as part of this API). Then `ExitAPI` gives:

* for late emissions, first arrivals at observer and sky along
  conformal light rays ending before each receiver's deadline;
* any such ray starts achronally, has a causal continuation to the
  receiver deadline, and visits on a sufficiently early fixed
  E seam enjoy uniform frequency comparison against the received photon.
  These assertions are individual for each observer and uniform in
  angle for the sky.

The long flight through earlier chambers is treated separately. Compare
Ao in the manuscript (and the transfer of the fixed-cost final readout to
the reflecting problem).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology World
open scoped Matrix

variable (w : Workspace) (B : Set w.N)
local notation "M" => B ∩ w.P
local notation "late" => 𝓝[>] (0 : ℝ)

/-- Spatial weight of a photon (norm of its spatial covector in
chamber coordinates; metric h). -/
def spWeight (k : Tangent w.N) : ℝ :=
  rad (sp ((jac (flat 4) w.N w.ec.symm (w.ec k.base))ᵀ *ᵥ (w.h.mat k.base *ᵥ k.vec)))

/-- Ray endpoint constraints used to analyze the early flight. -/
structure Door (T : ℝ) (m : ℕ) (p q : Tangent w.N)
    (r : ℝ → Tangent w.N) : Prop where
  ray : Ray w.h M p.base q.base r
  in_pre : q.base ∈ B
  after : q.base ∈ w.Upper ∨ (q.base ∈ w.E ∧ -(m * T) < w.t q.base)
  first : ∀ a ∈ Ico 0 1, ¬w.h.Chron B p.base (r a).base

/-- Uniform final-leg comparison, whenever the ray touches the seam. -/
def Fee (T : ℝ) (m : ℕ) (C : ℝ) (q : Tangent w.N) (r : ℝ → Tangent w.N) : Prop :=
  ∀ a ∈ Ico 0 1, (r a).base ∈ w.E → w.t (r a).base = -(m * T) →
    0 < spWeight w (r a) ∧
    C⁻¹ * spWeight w (r a) ≤ obsFreq w.h q.vec (r 1) ∧
    obsFreq w.h q.vec (r 1) ≤ C * spWeight w (r a)

/-- Arrival data for one listener at emission time -d. -/
structure Touch (γ : ℝ → Tangent w.N) (d : ℝ) (L : Listener w.N) : Prop where
  least : IsLeast (L.heard w.h B (γ (-d)).base) (L.first w.h B (γ (-d)).base)
  ear : Ear M B L (L.first w.h B (γ (-d)).base)
  pos : 0 < L.gap w.h B (γ (-d)).base
  exists_ray : ∃ r, Ray w.h M (γ (-d)).base (L.event w.h B (γ (-d)).base).base r
  cont : ContinuousAt (fun d => L.gap w.h B (γ (-d)).base) d

structure Paid (T : ℝ) (m : ℕ) (C : ℝ) (γ : ℝ → Tangent w.N)
    (d : ℝ) (L : Listener w.N) : Prop extends Touch w B γ d L where
  flights : ∀ r, Ray w.h M (γ (-d)).base (L.event w.h B (γ (-d)).base).base r →
    Door w B T m (γ (-d)) (L.event w.h B (γ (-d)).base) r ∧
    Fee w T m C (L.event w.h B (γ (-d)).base) r
  extend : w.h.Causal w.W (L.event w.h B (γ (-d)).base).base (L.pt L.stop)

/-- Allowed readout velocities at horizon endpoint. -/
def Across (v : Tangent w.N) : Prop :=
  w.h.Time v ∨ (w.h.IsCausal v ∧ v.base ∈ w.D \ w.P ∧ ∃ F : Sky w.N,
    F.Pre w.g w.h M B w.P w.D ∧ w.h.mat v.base *ᵥ v.vec = F.dΩ v.base)

/-- Causal framework and sky-arrival inputs. -/
structure Settings (H : Set w.N) (target : sph 2 → w.N) (sky : sph 2 → Listener w.N)
    (γ : ℝ → Tangent w.N) : Prop where
  lens : Lens w.h w.g M B w.P w.D
  gh : w.h.GH B
  push : w.h.PushUp w.D
  open_chron : ∀ x y, w.h.Chron w.D x y →
    ∀ᶠ p in 𝓝[w.D ×ˢ w.D] (x, y), w.h.Chron w.D p.1 p.2
  null_interior : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → w.h.Causal w.D x y → ¬w.h.Chron w.D x y →
    ∃ r, Ray w.h M x y r
  emit : ∀ᶠ d in late, (γ (-d)).base ∈ M ∧
    HasVelAt w.N (fun t => (γ t).base) (γ (-d)).vec (-d)
  ahead : ∃ x, ∀ᶠ d in late, w.h.Causal B x (γ (-d)).base
  escape : ∀ K, IsCompact K → K ⊆ w.P ∪ B → ∀ᶠ d in late, (γ (-d)).base ∉ K
  lit : ∀ y ∈ H, ∀ᶠ d in late, w.h.Chron w.D (γ (-d)).base y
  stop : ∀ θ, (sky θ).pt (sky θ).stop = target θ
  touch : ∀ᶠ d in late, ∀ θ, Touch w B γ d (sky θ)
  sky_mem : ∀ᶠ d in late, ∀ θ, ((sky θ).event w.h B (γ (-d)).base).base ∈ B \ M
  sky_end : ∀ᶠ d in late, ∀ θ, w.h.Causal w.D ((sky θ).event w.h B (γ (-d)).base).base
    ((sky θ).pt (sky θ).stop)
  sky_cont : ∀ᶠ d in late, Continuous (fun θ => (sky θ).event w.h B (γ (-d)).base)
  sky_limit : ∀ θ, ∃ v : Tangent w.N,
    Tendsto (fun p : ℝ × sph 2 => (sky p.2).event w.h B (γ (-p.1)).base)
      (late ×ˢ 𝓝 θ) (𝓝 v) ∧
    v.base = (sky θ).pt (sky θ).stop ∧ Across w B v
  gap_cont : ∀ᶠ d in late, Continuous (fun θ => (sky θ).gap w.h B (γ (-d)).base)
  gap_limit : ∀ θ, Tendsto (fun d => (sky θ).gap w.h B (γ (-d)).base) late (𝓝 0)

/-- Full-visibility case, linking the sky to generator labels by key. -/
abbrev Use (G : Graph.Horizon) (s : Strip w.N) (key : sph 2 → sph 2) :=
  Settings w (w.preA G s) (w.cylinder G s).image (fun θ => s.F (0, 1, key θ))

class ExitAPI : Prop where
  flat {w r data gi ge rp G F s winding massive a γ} :
    Workspace.SolvedA w r data gi ge rp G F s →
    w.h.GH (w.preA G s) →
    w.g.IsEmitter (w.preA G s ∩ w.P) winding massive a γ →
    w.g.Signal (w.preA G s ∩ w.P) w.σ w.P (w.cylinder G s).image (w.preA G s) a γ →
    F.Arrivals w.g w.h (w.preA G s ∩ w.P) (w.preA G s) a γ →
    Use w G s (fun θ => s.L (F.e (0, θ))) (F.listen (w.preA G s)) γ
  settings {w B H F winding massive a γ} :
    Workspace.Frame w →
    Sky.Pre F w.g w.h (B ∩ w.P) B w.P w.D →
    F.End w.g w.h (B ∩ w.P) B w.P w.D →
    w.g.IsEmitter (B ∩ w.P) winding massive a γ →
    w.g.Signal (B ∩ w.P) w.σ w.P H B a γ →
    F.Arrivals w.g w.h (B ∩ w.P) B a γ →
    Settings w B H (fun θ => F.e (F.cut B θ, θ)) (F.listen B) γ
  sky {w B H target sky γ} :
    Workspace.Frame w →
    w.Pre B →
    Settings w B H target sky γ →
    ∀ T m, ∃ C > 0, ∀ᶠ d in late, ∀ θ, Paid w B T m C γ d (sky θ)
  observer {w B H target sky γ T r a} :
    Workspace.Frame w →
    w.Pre B →
    Settings w B H target sky γ →
    0 < T →
    Observer w.g (B ∩ w.P) r a →
    (r 0).base ∈ H → (r 0).base ∈ w.P →
    Tendsto (fun d => (ride r a).gap w.h B (γ (-d)).base) late (𝓝 0) ∧
      ∀ᶠ m in atTop, ∃ C > 0, ∀ᶠ d in late, Paid w B T m C γ d (ride r a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight
