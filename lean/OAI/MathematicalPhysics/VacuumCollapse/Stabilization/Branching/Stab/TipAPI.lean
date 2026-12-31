module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Keeping support and tip conditions

Openness for some side conditions of the slot system (cf. Hc4,
especially for varying settings in calibration). In particular
while wave fields may have poor uniform bounds away from the tip,
the relevant tests only need low-order closeness at the tip.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open SmoothBranching.Ultra Set
open scoped ENat SmoothBranching.FastInstances

variable {θ : Turf}

structure Take.CloseTip (τ : Take θ) (σ : Hy (Take θ)) : Prop where
  setup : ∃ m : ℕ, 3 ≤ m ∧ Ha.Setup.Approx m τ.setup σ.setup
  period : Ev (σ.P = τ.P)
  damp : Ev (σ.damp = τ.damp)
  cut : Ev (σ.cut = τ.cut)
  rates : ‖σ.rates - τ.rates‖ ≺₀ 1
  frame : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ.P) → ‖σ.frame t - τ.frame t‖ ≺₀ 1
  j1 : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ.P) →
    ‖σ.u.j1.uncurry (σ.tip.tip t) - τ.u.j1.uncurry (τ.tip.tip t)‖ ≺₀ 1

class TipMakeAPI [Cusp.Engine] : Prop where
  safe {θ : Turf} {k : ℕ∞} {τ : Take θ} {σ : Hy (Take θ)} :
    τ.CloseTip σ → τ.Live k →
    Ev (σ.tip.Periodic σ.P) → Ev (σ.tip.Class (Cusp.buffer θ) univ) →
    Ev (σ.tip.Reg σ.cut univ ∧ σ.tip.Damped σ.P ∧ σ.Foot univ)
  align {θ : Turf} {τ : Take θ} :
    θ.Valid → 0 < τ.P → τ.tip.Periodic τ.P → τ.tip.Reg τ.cut univ → τ.tip.Law univ →
    Frame.Aligned τ.P τ.I τ.rates τ.frame ∧ Frame.Red θ.a τ.P τ.I τ.red τ.rates

namespace Take

export TipMakeAPI (align)

variable [Cusp.Engine]

/-- Remaining ingredients for making a nearby live take. -/
structure Adjuncts (τ : Take θ) (k : ℕ∞) : Prop where
  studio : Ha.StudioI τ.scene τ.damp τ.k τ.u k τ.P
  shrink : τ.scene = τ.setup.shrink
  smooth : τ.u.Class (θ.xt / 10) univ
  per : τ.u.Per univ
  fits : Ha.shopI.FitsOn univ τ.u
  periodic : τ.tip.Periodic τ.P
  base : τ.tip.Class (Cusp.buffer θ) univ
  slots : τ.tip.QClass (θ.xt / 20) univ
  law : τ.tip.Law univ

namespace CloseTip

export TipMakeAPI (safe)

theorem mkLive [TipMakeAPI] {τ : Take θ} {σ : Hy (Take θ)} {k : ℕ∞} {l : Hy ℕ∞}
    (h : τ.CloseTip σ) (hτ : τ.Live k) (ha : Ev (σ.Adjuncts l)) :
    Ev (σ.Live l) := by
  have hs := h.safe hτ (ha.mono fun h => h.periodic) (ha.mono fun h => h.base)
  filter_upwards [ha, hs, h.period] with i ha hs hp
  obtain ⟨hal, hr⟩ := align hτ.valid (hp.symm ▸ hτ.pos) ha.periodic hs.1 ha.law
  exact { ha with valid := hτ.valid, one := hp.symm ▸ hτ.one, reg := hs.1,
                  damped := hs.2.1, foot := hs.2.2, aligned := hal, red := hr }

end CloseTip
end Take

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
