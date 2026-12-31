module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.PickAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiEntry
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Meter
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Making trial configurations

See Hc4 and Hf4. Rebuild slots and rates from provisional take,
phase seed, and slot normalization. Used for trial takes in both
tuning and rendering. Control at nearby configurations
and in the polynomial-loss regime of the laser argument (see `K`).

Contract `RetakeAPI`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set SmoothBranching.Ultra
open scoped ENat SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

namespace Take

variable {θ : Turf}

/-- Reset to picks for red slots; cusp wave slots dummy. -/
def pretake (σ : Take θ) (seed : Bichar.Phase) (c : Frame.Rates) : Take θ :=
  { σ with
    rates := Frame.pick θ.a σ.P σ.I seed
    slots := fun t => (Frame.pickSlots θ.a σ.P σ.I seed c t, 0) }

/-- Update slots and rates. -/
def retake [Cusp.Engine] (σ : Take θ) (seed : Bichar.Phase) (c : Frame.Rates) : Take θ :=
  let t := σ.pretake seed c
  { t with slots := (t.tip.cast σ.P).q }

theorem retake_rates [Cusp.Engine] {τ σ : Take θ} {c : Frame.Rates} (hp : σ.P = τ.P) :
    (σ.retake τ.red c).rates = τ.adjust σ.u := by
  show Frame.pick θ.a σ.P σ.I τ.red = _
  rw [hp]; rfl

namespace Retake

structure Core (τ : Take θ) (σ : Hy (Take θ)) : Prop where
  period : Ev (σ.P = τ.P)
  damp : Ev (σ.damp = τ.damp)
  cut : Ev (σ.cut = τ.cut)
  shrink : Ev (σ.scene = σ.setup.shrink)
  per : Ev (Function.Periodic σ.u σ.P)
  canon : Ev (Phi.Canon σ.u)

/-- Near an ordinary reference. Allows different setup. -/
structure Ordinary (τ : Take θ) (σ : Hy (Take θ)) (c : Hy Frame.Rates) : Prop
    extends Core τ σ where
  setup : Ha.Setup.Approx (θ.pct 90) τ.setup σ.setup
  right : Ev (σ.setup.RightI ⊤ σ.P)
  freq : Ev (σ.k = 0 ∨ 1 ≤ σ.k)
  u : σ.u - τ.u ≺₀g[Phi.Low θ θ.xlo univ] 1
  norms : ‖c - τ.norms‖ ≺₀ 1

/-- Laser regime: near an intermediate center `tc`. -/
structure K (b : Budget) (τ : Take θ) (tc σ : Hy (Take θ)) (e : Hy Bichar.Phase)
    (c : Hy Frame.Rates) : Prop
    extends Core τ σ where
  smooth : Ev (tc.u.Class (θ.xt / 10) univ)
  aim : Frame.Aim b τ.P (θ.xt / 11) τ.u τ.rates τ.frame tc.u tc.rates tc.frame
  setup : Ev (σ.setup = τ.setup)
  studio : Ev (Ha.StudioI σ.scene σ.damp σ.k σ.u ⊤ σ.P)
  u : σ.u - tc.u ≺₀g[b, Phi.Low θ θ.xlo univ] 1
  seed : ‖e - tc.red‖ ≺₀[b] 1
  norms : ‖c - tc.norms‖ ≺₀[b] 1

/-! Conclusions on the reconstructed take(s) `t`. -/

structure Ok [Cusp.Engine] (τ : Take θ) (c : Hy Frame.Rates) (t : Hy (Take θ)) : Prop where
  live : Ev (t.Live ⊤)
  norms : Ev (t.norms = c)
  red : ‖t.red - τ.red‖ ≺₀ 1
  rates : ‖t.rates - τ.rates‖ ≺₀ 1
  like : Cusp.Like univ t.tip τ.tip

structure OkOrd [Cusp.Engine] (τ : Take θ) (c : Hy Frame.Rates) (t : Hy (Take θ)) : Prop
    extends Ok τ c t where
  slots : t.slots - τ.slots ≺₀g[Gauge.ofNorm.cube (θ.xt / 50) univ] 1

structure Bounds (b : Budget) (B : Hy Box) (τ : Take θ) (t : HC (Take θ)) : Prop where
  red : B.N t.red ≲[b] 1
  rates : B.N t.rates ≲[b] 1
  slots : t.slots ≲g[b, (Gauge.ofNorm.cube (θ.xt / 50) univ).box B] 1
  sleeve : Cusp.Sleeve B univ τ.cut t.tip

end Retake

end Take

class RetakeAPI [Cusp.Engine] : Prop where
  retake_self {θ : Turf} {τ : Take θ} {g : ℕ∞} :
    τ.Live g → τ.retake τ.red τ.norms = τ
  ordinary {θ : Turf} {τ : Take θ} {g : ℕ∞} {σ : Hy (Take θ)} {c : Hy Frame.Rates} :
    τ.Live g → θ.pct 90 ≤ g → Take.Retake.Ordinary τ σ c →
    Take.Retake.OkOrd τ c (σ.retake τ.red c)
  laser {θ : Turf} {τ : Take θ} {b : Budget} {tc σ : Hy (Take θ)}
    {e : Hy Bichar.Phase} {c : Hy Frame.Rates} :
    τ.Live ⊤ → Take.Retake.K b τ tc σ e c →
    Take.Retake.Ok τ c (σ.retake e c)
  ordinary_cube {θ : Turf} {τ : Take θ} {g : ℕ∞} {B : Hy Box} {σ : HC (Take θ)}
    {c : HC Frame.Rates} :
    τ.Live g → θ.pct 90 ≤ g → Ev (B.dim ≤ 32) →
    (∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) → Take.Retake.Ordinary τ (vertex i σ) (vertex i c)) →
    (σ.u ≲g[(Phi.Low θ θ.xlo univ).box B] 1) →
    (σ.setup.wires ≲g[(Ha.Setup.iso (θ.pct 90)).box B] 1) →
    (B.N c ≲ 1) →
    Take.Retake.Bounds .base B τ (σ.retake τ.red c)
  laser_cube {θ : Turf} {τ : Take θ} {b : Budget} {B : Hy Box} {σ : HC (Take θ)}
    {e : HC Bichar.Phase} {c : HC Frame.Rates} :
    τ.Live ⊤ → Ev (B.dim ≤ 16) →
    (∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      ∃ tc, Take.Retake.K b τ tc (vertex i σ) (vertex i e) (vertex i c)) →
    (σ.u ≲g[b, (Phi.Low θ θ.xlo univ).box B] 1) →
    (B.N e ≲[b] 1) →
    (B.N c ≲[b] 1) →
    Take.Retake.Bounds b B τ (σ.retake e c)

namespace Take.Live

export RetakeAPI (retake_self)

end Take.Live

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
