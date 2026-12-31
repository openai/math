module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Chart.Chart
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharp crop and lift bounds

For the error estimate of the high parametrix (cf. Zb), transferring
between the unit dyadic scale used to measure uniformly local norms
and the much larger torus patch must not cost a factor exponential in
the depth. Here are bounds with the desired width dependence in the
leading norm, allowing losses on a lower norm. We apply a sharp change
of scale and use the radial weights to cancel its scaling factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Chart

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Micro

def wsrc (w : ℕ) (s : ℝ) (x : V 4) : ℝ :=
  rad x ^ s * src w x

def wout (w : ℕ) (s : ℝ) (x : V 4) : ℝ :=
  γ w x * rad x ^ s

theorem mask_wsrc (w : ℕ) (s : ℝ) : Mask (wsrc w s) := by
  rw [show wsrc w s = src w * (fun x => rad x ^ s) from
    funext fun _ => mul_comm ..]
  exact (mask_src w).mul_off fun _ hx =>
    (contDiffAt_rad hx).rpow_const_of_ne (rad_eq_zero.not.mpr hx)

theorem mask_wout (w : ℕ) (s : ℝ) : Mask (wout w s) :=
  (mask_γ w).mul_off (θ := fun x => rad x ^ s) fun _ hx =>
    (contDiffAt_rad hx).rpow_const_of_ne (rad_eq_zero.not.mpr hx)

class SharpAPI : Prop where
  look_bound (s : ℝ) : ∃ C > 0, ∀ w : ℕ, ∃ D > 0,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E} {r t},
      LocBall (sob s) f r →
      LocBall (sob (s-1)) f t →
      ∀ j, TorBall (sob s) (look j (wsrc w s) f) (C * r + D * t)
  ret_bound (s : ℝ) : ∃ C > 0, ∀ w : ℕ, ∃ D > 0,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℤ → V 4 → E} {r t},
      (∀ j, TorBall (sob s) (look 0 (wout w s) (v j)) r) →
      (∀ j, TorBall (sob (s-1)) (look 0 (wout w s) (v j)) t) →
      LocBall (sob s) (patchSum (ret w) v) (C * (w + 1) * r + D * t)

export SharpAPI (look_bound ret_bound)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Chart
