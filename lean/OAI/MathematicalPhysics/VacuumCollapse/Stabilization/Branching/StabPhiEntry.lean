module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

/-!
# Gauge levels and rate rows for period fitting

See Hc. For trial fields and their variations we work at either of two
levels, usually `xlo`, also `xhi` in nonlinear rendering. `Low` describes
trial fields, `Rich` the output of an improvement map, `Good` a source-term
norm.

`signal` expresses how the four rates respond to a metric field change. Uses
total linear extension (outside the intended domain need not be correct).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

def Turf.pct (θ : Turf) (n : ℕ) := θ.S * n / 100

namespace Stab

open Branching.EAlg SmoothBranching.EAlg Set
open scoped SmoothBranching.FastInstances

namespace Phi

def Canon (u : Ground (Ten ℝ)) : Prop :=
  u.Per univ ∧ Ha.shopI.FitsOn univ u

variable (θ : Turf) (k : ℕ) (T : Set ℝ)

def mins : ℝ := k + (θ.cash : ℝ) / 2

abbrev Low : Gauge (Ground (Ten ℝ)) := Ground.WS k θ.xt T

abbrev Good : Gauge (Ground (Ten ℝ)) :=
  Ground.WS ((k : ℝ) + θ.cash) (θ.xt - 1) T

abbrev Rich : Gauge (Ground (Ten ℝ)) :=
  Ground.WS ((k : ℝ) + 50) (θ.xt + 1) T

end Phi

namespace Take

variable {θ : Turf} (τ : Take θ)

theorem Live.canon [Cusp.Engine] {k} {τ : Take θ} (h : τ.Live k) :
    Phi.Canon τ.u :=
  ⟨h.per, h.fits⟩

def Audible (v : Ground (Ten ℝ)) : Prop :=
  Function.Periodic v τ.P ∧ (Ground.Iso (θ.xt / 1000) univ).mem v

def rawSignal (v : Ground (Ten ℝ)) : Frame.Rates :=
  deriv (fun t : ℝ =>
    let g := τ.I + t • τ.dI v
    Frame.read θ.a τ.P g (Frame.locate τ.P g τ.red)) 0

def signal : Ground (Ten ℝ) →ₗ[ℝ] Frame.Rates :=
  Ha.total τ.Audible τ.rawSignal

/-- Read rates using the old phase as a seed. -/
def adjust (u : Ground (Ten ℝ)) : Frame.Rates :=
  Frame.read θ.a τ.P (Ha.met u) (Frame.locate τ.P (Ha.met u) τ.red)

end Take

open SmoothBranching.Ultra Filter
open scoped Topology ENat

local notation "Field" => Ground (Ten ℝ)

class SignalAPI [Cusp.Engine] : Prop where
  signal_eq {θ : Turf} {τ : Take θ} {k : ℕ∞} {v : Field} :
    τ.Live k → τ.Audible v → τ.signal v = τ.rawSignal v
  path {θ : Turf} {τ : Take θ} {k : ℕ∞} {v : Field} {e : ℝ → Bichar.Phase}
    {r : ℝ → Frame.Rates} :
    τ.Live k → τ.Audible v → e 0 = τ.red → ContinuousAt e 0 →
    (∀ᶠ t in 𝓝 0, Frame.Red θ.a τ.P (τ.I + t • τ.dI v) (e t) (r t)) →
    HasDerivAt r (τ.signal v) 0
  adjust_self {θ : Turf} {τ : Take θ} {k : ℕ∞} :
    τ.Live k → τ.adjust τ.u = τ.rates
  secant {θ : Turf} {τ : Take θ} {k : ℕ∞} {v : Field} {u w : Hy Field} {δ : Hy ℝ} :
    τ.Live k → τ.Audible v → Ev (Function.Periodic u τ.P) → Ev (Function.Periodic w τ.P) →
    Ev (0 < δ) → δ ≺₀ 1 → u - τ.u ≺₀g[Ground.Iso (θ.xt / 1000) univ] 1 →
    δ⁻¹ • (w - u) - v ≺₀g[Ground.Iso (θ.xt / 1000) univ] 1 →
    ‖δ⁻¹ • (τ.adjust w - τ.adjust u) - τ.signal v‖ ≺₀ 1
  tendsto {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} {k : ℕ∞} {v : Field} {w : Hy Field} :
    τ.Live k → Ev (∃ k', σ.Live k') → Ev (σ.P = τ.P) → ‖σ.red - τ.red‖ ≺₀ 1 →
    σ.u - τ.u ≺₀g[Ground.Iso (θ.xt / 1000) univ] 1 →
    τ.Audible v → Ev (Function.Periodic w τ.P) →
    w - v ≺₀g[Ground.Iso (θ.xt / 1000) univ] 1 →
    ‖σ.signal w - τ.signal v‖ ≺₀ 1

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
