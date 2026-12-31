module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

-- internal

/-!
# Transforming higher partials by axis steps

The map on inputs takes each coordinate direction to a constant multiple
of another such direction: anisotropic scaling, restricting to coordinate
slices, etc. We don't need global smoothness or finite-dimensionality here.
See also Calc.Higher (`pds_partial_axes_smul` allows directions that map to zero
without even choosing a target axis).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {U V E ι κ : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Axes U ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Axes V κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : U → V} {f : V → E} {x : U}

/-- Chain rule for `pds` and axis steps. -/
theorem pds_steps (j : ι → κ) (d : ι → ℝ) (ha : Differentiable ℝ a)
    (hd : ∀ y i, pd i a y = d i • axis V (j i))
    (w : List ι) (hf : CAt w.length f (a x)) :
    pds w (fun y => f (a y)) x = (w.map d).prod • pds (w.map j) f (a x) := /-impl-/ by
  simpa using pds_partial_axes_smul (some ∘ j) d ha (fun i y => hd y i) w hf

/-- Axis steps, and a continuous linear map on outputs. -/
theorem pds_steps_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (j : ι → κ) (d : ι → ℝ) (ha : Differentiable ℝ a)
    (hd : ∀ y i, pd i a y = d i • axis V (j i))
    (w : List ι) (hf : CAt w.length f (a x)) :
    pds w (fun y => L (f (a y))) x = (w.map d).prod • L (pds (w.map j) f (a x)) := /-impl-/ by
  rw [pds_steps (f := fun y => L (f y)) j d ha hd w (hf.clm L),
    pds_clm L _ (by simpa)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
