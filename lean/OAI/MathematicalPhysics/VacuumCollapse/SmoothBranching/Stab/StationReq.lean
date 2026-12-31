module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program

/-!
# Ticket requests

Requests for the tuned station for one plate, or in a neighborhood of the
limiting station. Ah4.3 / Vp / Hc8.2.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section

/-- Fields:
* `h`: wavelength parameter for detuning. Zero for bare requests.
* `alpha1`: target red rate, absolute.
* `pin`: target normalized reading at the E pin (`Pin.Device.scale`).
  For unpinned jobs this output is not on the meter board; we may
  use a dummy small value (e.g. zero).
* `slip`: **inverse** of desired slip `N` (or zero if bare).
* `tilt`: requested changes to link jets. Not the same as the tilt controls used
  when programming. -/
@[ext] structure Req where
  h : ℝ
  alpha1 : ℝ
  pin : ℝ
  slip : Code.Node → ℝ
  tilt : Hb.TiltKey → ℝ
  deriving Inhabited

def Req.base (a : ℝ) : Req := ⟨0, a, 0, 0, 0⟩

/-- Admissible ranges. Slip range here even at unused nodes, for convenience. -/
def Req.ok (q : Req) (Λ P : ℝ) : Prop :=
  (q.h = 0 ∧ q.slip = 0) ∨
    (q.h ∈ Set.Ioo 0 1 ∧
      ∀ n, q.slip n * Real.log q.h⁻¹ / P ∈ Set.Icc (Λ / 10) (10 * Λ))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
