module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Root
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Songline -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear

-- internal

/-!
# Axial transport of the leading column [V] F3.4

The root velocity definition only directly matches gauge projection;
the transport law follows by the lorenz and project laws.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Cyl ER Filter Topology Set

variable {c : Config} {r : Conductor c} {s t : ℝ}

/-- The root lift along the axis. -/
@[expose] def liftTT (r : Conductor c) (t : ℝ) := liftColumn (r.metric t) (r.s t)

-- begin internal

private lemma lift_col (r : Conductor c) (t : ℝ) (x : X 2) :
    r.liftTT t x = col (r.base t (r.voices t)) x := by rw [base_eq]; rfl

-- end internal

lemma tt_deriv (ω s t : ℝ) (x : X 2) :
    HasDerivAt (fun u => rot (2*ω*(u-s)) x)
      (Raw.ttDrift ω (rot (2*ω*(t-s)) x)) t := /-impl-/ by
  have d := ((hasDerivAt_id' t).sub_const s).const_mul (2*ω)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · refine ((d.cos.mul_const (x 0)).sub (d.sin.mul_const (x 1))).congr_deriv ?_
    simp [Raw.ttDrift, rot]
    ring
  · refine ((d.sin.mul_const (x 0)).add (d.cos.mul_const (x 1))).congr_deriv ?_
    simp [Raw.ttDrift, rot]
    ring

lemma rot_init (x : X 2) : rot 0 x = x := /-impl-/ by
  funext i; fin_cases i <;> simp [rot]

lemma lift_linear (r : Conductor c) (t : ℝ) : IsLinearMap ℝ (r.liftTT t) := /-impl-/ by
  rw [funext (lift_col r t)]
  exact LinearMap.isLinear _

theorem liftTT_deriv (h : ∀ᶠ u in 𝓝 t, r.Plays u)
    {y : ℝ → X 2} {dy : X 2} (hy : HasDerivAt y dy t) :
    HasDerivAt (fun u => r.liftTT u (y u))
      (r.shiftedE t (r.liftTT t (y t)) + r.liftTT t (dy - Raw.ttDrift r.v.ω (y t))) t := /-impl-/ by
  have d := run_col ((runs_of_plays h).base_deriv h.self_of_nhds.voices) hy
  rw [drift_col, mul_zero, zero_smul, sub_zero, sub_add_eq_add_sub, add_sub_assoc, ← map_sub] at d
  simp_rw [lift_col]
  exact d

lemma spinning (h : ∀ᶠ u in 𝓝 t, r.Plays u) (d : ℝ) (v : X 2) :
    let spin := fun s => r.liftTT s (rot (2 * r.v.ω * (s - d)) v)
    HasDerivAt spin (r.shiftedE t (spin t)) t := /-impl-/ by
  have D := liftTT_deriv h (tt_deriv r.v.ω d t v)
  rwa [sub_self, (r.lift_linear t).map_zero, add_zero] at D

theorem liftTT_prop (h : ∀ u ∈ uIcc s t, ∀ᶠ w in 𝓝 u, r.Plays w) (y : X 2) :
    Ode.prop r.shiftedE s t (r.liftTT s y) =
      r.liftTT t (rot (2*r.v.ω*(t-s)) y) := /-impl-/ by
  have co : Ode.Coeff r.shiftedE s t := fun u hu => (runs_of_plays (h u hu)).cont_shiftedE
  let v := fun u => r.liftTT u (rot (2*r.v.ω*(u-s)) y)
  have init : v s = r.liftTT s y := by simp [v, rot_init]
  rw [← init]
  refine (co.eq_prop_apply (f := v) ?_).symm
  intro u hu
  exact (spinning (h u hu) s y).hasDerivWithinAt

/-- Include the power of depth in axial transport of a leading column,
in the case with zero amplitude growth rate μ. Allow arbitrary time
origin (`d`) for the rotation and depth, as needed to play echoes. -/
theorem column_derivative (h : ∀ᶠ s in 𝓝 t, r.Plays s)
    (ha : r.mu t = 0) (v : X 2) (d : ℝ) :
    let spin := fun s => r.liftTT s (rot (2 * r.v.ω * (s - d)) v)
    let amp := fun s => Wedge.depth r.v 0 (s - d) ^ m r.v
    HasDerivAt (fun s => amp s • spin s) (r.axialE t (amp t • spin t)) t := /-impl-/ by
  intro spin amp
  have da : HasDerivAt amp (r.shift t * amp t) t := by
    rw [shift, ha, add_zero]
    simp only [amp, Wedge.depth, ← Real.exp_mul, sub_zero]
    exact ((((hasDerivAt_id' t).sub_const d).const_mul r.v.κ).mul_const (m r.v)).exp.congr_deriv (by ring)
  refine (da.smul (spinning h d v)).congr_deriv ?_
  simp only [shiftedE, map_smul, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  module

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
