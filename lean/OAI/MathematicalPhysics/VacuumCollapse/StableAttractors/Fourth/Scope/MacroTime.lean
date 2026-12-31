module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

-- internal

/-!
# Choosing step sizes after the geometry
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope

set_option autoImplicit false

public section
noncomputable section

open Ep (K)
variable [Epoch] {R : Region} {δ : ℋ ℝ} {S : Scale}

theorem margin (h : Scope R δ S) : Margin δ := /-impl-/
  Forecast.margin h

theorem inv (h : Scope R δ S) : S.Bd 0 δ⁻¹ := /-impl-/
  Forecast.inv h

theorem sub (h : Scope R δ S) : K.Bd 0 S.val := /-impl-/
  Forecast.sub h

theorem price (h : Scope R δ S) : Ep.a * Ep.dr ≤ R.soft := /-impl-/
  Forecast.price h

/-- Given required incidence margin η, choose a sufficiently short step (D large).
The optional `x` can force the step tiny relative other subpower quantities too. -/
theorem clock (h : Scope R δ S) (η : ℋ ℝ) (hη : Margin η) {x : ℋ ℝ}
    (hx : K.Bd 0 x) :
    ∃ D : Scale, (Clock.mk δ S η D).Good R ∧ D.Bd 0 x := /-impl-/ by
  obtain ⟨D, hd, big⟩ := K.exists_slower (I := ℕ) fun
    | 0 => S.val
    | 1 => η⁻¹
    | 2 => Real.log K.val
    | _ => x
  exact ⟨D, ⟨h, hη, big 0 h.sub, big 1 hη.inv, big 2 K.log_mag.bd, hd⟩, big 3 hx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope
