module

public import OAI.NumberTheory.BSD.Prob.Penalty.OK

/-!
# Single-penalty saturation at the endpoints

The variation argument works on intervals presented by pairs of templates.
At each probe we have pressure `W` and corresponding one-penalty costs
`capCost r W X`. This file packages endpoint properties used to control
pressure in the interval, without any hypothesis that the ambient pressure
already comes from an actual degree.

Later files supply the uniform pressure estimates and bounds for the
interval law.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C10
open Filter
open scoped Topology

variable {L : Type*}

/-- Single-penalty cost limits for endpoint templates with saturation at
the lower endpoint. `c` is the limiting cost there, `s` a saturation slope.
In context `a ≤ b`, `0 ≤ s`. -/
structure CapEnds (r : L → ℝ) (W : ℝ → Penalty L → ℝ)
    (a b : L) (c s : ℝ) : Prop where
  lo : Tendsto (fun t => capCost r W a t t) atTop (𝓝 c)
  hi : Tendsto (fun t => capCost r W b t t) atTop (𝓝 0)
  sat {t v v' : ℝ} : 0 < t → s ≤ v → v ≤ v' →
    capCost r W a t v = capCost r W a t v'

end OAI.NumberTheory.BSD.C10
