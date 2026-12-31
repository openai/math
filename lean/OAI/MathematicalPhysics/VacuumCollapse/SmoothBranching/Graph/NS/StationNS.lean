module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphere
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Angular dynamics of a station: hypotheses

The closed pin horizon hypotheses of Ac1.1 on periodic angular
dynamics and rates at the two poles. The reader may want to compare
the "geometry" hypotheses there.

We use a return-map formulation of hyperbolicity and of the upper
bound on absolute sink tangent rates. Instead of eigenvalues we ask
that norms along the poles tend to zero (in the contracting directions);
for the sink also that the derivatives over negative iterates,
rescaled by `exp (-χ T/R)`, tend to zero (`T` the positive time length,
`R` the bunching order). Equivalently the corresponding spectral radii
are less than 1: derivatives of powers of a return compose even with
our ambient convention of always projecting from an annular
neighborhood to the sphere first.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology SphereField

variable {d : ℕ}

/-- Angular Jacobian from time s to time t. Project the input to
the sphere to use ordinary Fréchet derivatives. -/
def jacStep (B : ℝ × V d → V d) (s t : ℝ) (x : V d) : V d →L[ℝ] V d :=
  fderiv ℝ (fun y => (odeC B).flow s (dir y) t) x

structure Periodic (B : ℝ × V d → V d) (P : ℝ) : Prop where
  field : Good B 1 univ
  period (t : ℝ) (x : V d) : B (t + P, x) = B (t, x)
  pos : 0 < P

structure Dynamics (B : ℝ × V d → V d) (P : ℝ) (src sink : V d) (R : ℕ) (χ : ℝ) :
    Prop extends Periodic B P where
  rad_src : rad src = 1
  rad_sink : rad sink = 1
  ne : src ≠ sink
  src_fixed : φ B (P, src) = src
  sink_fixed : φ B (P, sink) = sink
  src_basin {x : V d} : rad x = 1 → x ≠ sink →
    Tendsto (fun n : ℕ => φ B (-(n * P), x)) atTop (𝓝 src)
  sink_basin {x : V d} : rad x = 1 → x ≠ src →
    Tendsto (fun n : ℕ => φ B (n * P, x)) atTop (𝓝 sink)
  src_jac : Tendsto (fun n : ℕ => ‖jacStep B 0 (-(n * P)) src‖) atTop (𝓝 0)
  sink_jac : Tendsto (fun n : ℕ => ‖jacStep B 0 (n * P) sink‖) atTop (𝓝 0)
  R_pos : 0 < R
  chi_pos : 0 < χ
  sink_rate : Tendsto
    (fun n : ℕ => Real.exp (-χ * (n * P) / R) * ‖jacStep B 0 (-(n * P)) sink‖) atTop (𝓝 0)

/-- Rate `a` for the contact multiplier. Its integral expanding
one period is `0` at the source and `-χ*P` at the sink. -/
structure Rates (B : ℝ × V d → V d) (P : ℝ) (src sink : V d) (χ : ℝ)
    (a : ℝ × V d → ℝ) : Prop where
  period (t : ℝ) (x : V d) : a (t + P, x) = a (t, x)
  cd (t : ℝ) {x : V d} : rad x = 1 → ContDiffAt ℝ 0 a (t, x)
  int_src : (∫ t in (0:ℝ)..P, a (t, φ B (t, src))) = 0
  int_sink : (∫ t in (0:ℝ)..P, a (t, φ B (t, sink))) = -χ * P

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS
