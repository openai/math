module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.GasAPI

/-!
# Low-order ingredient for the averaging gain

Uniform C/characteristic input to the L² estimate in gas smoothing.
The flow here belongs to the *second* seed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg MeasureTheory Damping.Driver
open Ultra Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Cylindrical velocity pair. The spacetime part needs a radial factor
to act on spacetime functions (see `Driver.raw`). -/
def vPair (g : Tensor) (z : Pt) : Pt :=
  (Bichar.tang (met g z.1) z.2, turn (met g z.1) (jet (met g) z.1) z.2)

/-- Pointwise and characteristic bounds fed into the L² estimate.
`F` is the phase density of the stress difference and `U` the brightness
difference. In the Duhamel inequality, the terminal term is absent if
the backward flow ends across the launch section; otherwise we retain
the exact reciprocal multiplier. `r` bounds the change in *seed* launch
data, before squaring. -/
structure Ingredient (d d' : Seed) (T : ℝ) (K : Set (Mat 4 4)) (C : ℝ)
    (U : Pt → ℝ) (F : Pt → Ten ℝ) : Prop where
  range : ∀ x, x ≠ 0 → met d'.1 x ∈ K
  cont : ContinuousOn (cnorm 1 (d'.1 - d.1)) X
  cd_vPair : ∀ z ∈ Driver.shell, ContDiffAt ℝ 1 (vPair d'.1) z
  vPair_bound : ∀ z ∈ Driver.shell,
    ‖vPair d'.1 z‖ + ‖(fderiv ℝ (vPair d'.1) z).comp (scale (rad z.1))‖ ≤ C
  cont_U : ContinuousOn U Driver.shell
  bound_U : ∀ z ∈ Driver.shell, |U z| ≤ C
  cd_F : ∀ z, z.1 ≠ 0 → ContDiffAt ℝ 1 F z
  supp_F : ∀ z, z.1 ≠ 0 → rad z.2 ∉ Icc (3/4) (5/4) → F z = 0
  moment : ∀ x, x ≠ 0 → stressSeed d' x - stressSeed d x = ∫ p, F (x,p)
  bound_F : ∀ z ∈ Driver.shell,
    ‖F z‖ + ‖fderiv ℝ F z (raw d'.1 z)‖ ≤ C * (|U z| + cnorm 1 (d'.1 - d.1) z.1)
  duhamel : ∀ (σ : ℝ), |σ| = 1 → ∀ r, (phaseGauge 1 0).ball (d'.2 - d.2) r →
    ∀ z ∈ Driver.shell, 0 ≤ σ * z.1 0 →
    let Φ := fun t => driver.flow d'.1 (-σ * t) z
    |U z| ≤
      C * (r + ∫ t in Ioc (0:ℝ) T, cnorm 1 (d'.1 - d.1) (Φ t).1) +
      if 0 ≤ σ * (Φ T).1 0 then |U (Φ T)| / driver.J d'.1 (-σ * T) z else 0

class IngredientAPI : Prop where
  ingredient {d d' : Hy Seed} : Gate 1 0 d → Gate 1 0 d' →
    ∀ T : ℝ, 0 < T →
    ∃ K : Set (Mat 4 4), IsCompact K ∧ (∀ M ∈ K, Sliced M) ∧
      ∃ C > 0, Ev (∃ U F, Ingredient d d' T K C U F)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
