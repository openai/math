module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasSignal

/-!
# Challenges needed for emission

Certificates for spectral gaps (along a route) and for rank jumps (at
the knees). Inputs to geometric optics; see PRS III–IV.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Set

variable (l : Loc) (toll : Hy ℝ) (d : Hy (Bool → ℝ))

/-- Test with no border all around the spectral circle. -/
structure ClearCircle (β : Hy ℝ) : Prop where
  challenged (side : Bool) (z : Hy ℂ) :
    Ev (‖z‖ = Real.exp (β * l.site.period)) →
    l.Challenge toll d side z Replay.Band.blank 0

/-- Certify both gaps, and additionally test between them on a real
interval with one scalar border. Seek a robust sign change in that
part of the inverse that sends the scalar reading to the border knob. -/
structure ClearJump (β γ : Hy ℝ) : Prop where
  ordered : Ev (γ ≤ β)
  upper : l.ClearCircle toll d β
  lower : l.ClearCircle toll d γ
  between (side : Bool) :
    ∃ x y : Hy ℝ, ∃ b : Hy Replay.Band,
      Ev (b.active = true) ∧ Ev (x ≤ y) ∧
      (∀ z : Hy ℝ, Ev (z ∈ Icc x y) →
        Ev (|z| ∈ Icc (Real.exp (γ * l.site.period)) (Real.exp (β * l.site.period))) ∧
        ∃ e : Hy ℂ, l.Challenge toll d side (Complex.ofReal z) b e) ∧
      ∃ u v : Hy ℂ,
        l.Challenge toll d side (Complex.ofReal x) b u ∧
        l.Challenge toll d side (Complex.ofReal y) b v ∧
        Ev (u.re * v.re < 0) ∧ 1 ≲[l.scale.sub] u.re ∧ 1 ≲[l.scale.sub] v.re

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc
