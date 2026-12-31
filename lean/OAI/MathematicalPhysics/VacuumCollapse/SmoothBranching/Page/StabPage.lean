module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabTurf

/-!
# Tape pages

Hc4.1. Use the comoving profile representation, with moments built in:
the actual waveform on the page is `Weyl.Dv θ.L p`. Require `p` supported
in some `ann R`, keeping its angular support compact away from zero.

For built-in tape and controls require additionally `p = Page.long θ q`
for `q` of compact support (also longitudinal) through the undetuned tuning
and Baire argument. This adds `θ.μ` moments. To run the detuned calibration
we approximate by band-limited (noncompact) tape, with convergence through
weights `Page.cost θ`; see also `Weyl.paper`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

abbrev Page := Weyl.Profile (Fin 2)

namespace Page

def long (θ : Turf) : Page →L[ℝ] Page := Weyl.Dv θ.μ

def ann (R : ℝ) : Set (V 3) :=
  {x | R⁻¹ ≤ ‖(fun i : Fin 2 => x i.succ)‖ ∧ ‖(fun i : Fin 2 => x i.succ)‖ ≤ R}

def box (R : ℝ) : Set (V 3) :=
  ann R ∩ {x | |x 0| ≤ R}

def In (R : ℝ) (p : Page) : Prop :=
  Function.support p ⊆ ann R

def Built (θ : Turf) (p : Page) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ q : Page, Function.support q ⊆ box R ∧ p = long θ q

def cost (θ : Turf) : ℕ := θ.S ^ 100

end Page

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
