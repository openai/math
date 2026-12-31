module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Long.Long
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbDefs

/-!
# Impulse responses from the calibrated solver

We explain why, for the purpose of long-time stability, we can use
calibrated solvers **directly** on suitably downscaled force pulses.
In particular for this step we do not require differentiating the
solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Response

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

open PDE Ultra CPU
open Param (YY)

local notation "X" => V 4
local notation "Z" => V 10
local notation "Field" => X → Z

/-- Construction of impulse responses from the solver. -/
class API : Prop where
  drivable [Clock] [ClockOK] (A S : Hy ((Field) → Field)) (a : Hy ℝ)
      (ha : Std YY a)
      (bound : ∀ f : Hy Field, Ch 1 a f → Ch 1 0 (S f))
      (solved : ∀ f : Hy Field, Ch 1 a f →
        Scaled (∀ x : Hy X, InCh x → ∀ k : Hy ℕ, Std YY k →
          jnorm k (A (S f) - f) x ≺[powb] 1))
      (path : ∀ [Scale] (c : Hy ℝ), Alive c → ∀ f : Hy (ℝ → Field),
        (∀ t : Hy ℝ, Lim t → Ch 1 a (f t)) →
        ChPath c f → ChPath c (fun t => S (f t))) :
    Long.Drivable (S 0) A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Response
