module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbum

/-!
# Trace of a variation on a ribbon

Local building block for a scalar (or vector valued) variation, expressed
in tube coordinates (ribbon label, transverse, longitudinal parameter).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon

/-- Edge and carrier envelopes, in tube coordinates. -/
structure Readout (E : Type) where
  p : X 4 → E
  h : X 4 × ℝ → E
  deriving Inhabited

namespace Readout

/-- Collar with required exact zeros. No collar imposed here at time ends. -/
def closed (c : Case) (x : X 4) : Prop :=
  7.1 * c.s.r ≤ |x 0| ∨ 0.9 * c.s.width ≤ ‖xx x‖

/-- Derivative cost in tube coordinates for width `b`.
On a tail, `ti` incorporates parabolic transverse scaling. -/
def wt (R b : ℝ) (c : Case) (x : X 4) : X 4 :=
  ixt R (fun i => R / (b * c.s.ti (x 3) i)) R

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a tube point, read an assembled variation (typically minus a host
part). `val`: value there, `size`: amplitude budget.
For `p` the derivative costs improve away from the tape axis. For `h`
the factor `rh ^ n` gives rapid decay in transverse distance relative
to the (diffraction-widened) core scale. -/
structure At (K : Scale) (R : ℋ ℝ) (a : ℋ (Readout E))
    (c : ℋ Case) (x : ℋ (X 4)) (val : ℋ E) (size : ℋ ℝ) : Prop where
  value : Ev (val = a.p x + a.h (x, x 0 / c.s.lam))
  periodic : Ev (∀ θ, a.h (x, θ + 2 * Real.pi) = a.h (x, θ))
  zero : Ev (closed c x → a.p x = 0 ∧ ∀ θ, a.h (x, θ) = 0)
  p : K.g.Sym ⊤ a.p x (wt R (c.s.ℓ + ‖xx x‖) c x) size
  h (θ : ℋ ℝ) (n : ℕ) : K.g.Sym ⊤ a.h (x, θ)
      (Sum.elim (wt R c.s.ℓ c x) (fun _ => R)) (size * c.s.rh x ^ n)

end Readout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
