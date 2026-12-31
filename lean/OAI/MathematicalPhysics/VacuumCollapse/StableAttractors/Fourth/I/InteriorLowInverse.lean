module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorForwardProof
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Sound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.Waves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.SoundZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorRoughSlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

/-!
# Assembling the rough parametrix

First collect common ingredients (in particular the wave solver),
for any job with slot and frame hypotheses, at an admissible
exponential rate. Here we bring in the actual local solvers and
cavity lift.

For rough jobs we now get `Ready` (see Interior.Theory). Interior.Rough
uses this; Interior.Inverse will put together the nominal case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open scoped Tactic.Generic

open Ep (Weight)

structure Ingredients [Epoch] (j : Job) (γ : ℋ ℝ) : Prop
    extends Weight γ, Front j γ where
  lift : Lifts j γ
  wave (C : j.Coil) : Drop.Sound C → WaveSolver j γ C
  single : WaveSolver j γ 0

theorem ingredients : Usually (
    ∃ A : ℝ, ∀ j : Job, Rack j → ∀ γ : ℋ ℝ, j.Rate γ A → Ingredients j γ) := by
  generic e =>
    obtain ⟨A, hl⟩ := demand% Ep.Fill.lift
    obtain ⟨B, reduce⟩ := demand% Bad.reduces
    have : Ground := ⟨demand% Ep.wedges⟩
    have := demand% ladder
    let M := max (max A B) 1
    refine ⟨M, fun j rack γ h => ?_⟩

    have w := h.toWeight
    have rate (a : ℝ) (le : a ≤ M) : j.Rate γ a :=
      ⟨w, fun eq => (h.high eq).mono fun k => le.trans k⟩
    have l := hl j γ (rate A (le_max_of_le_left (le_max_left ..)))
    have r := reduce j γ (rate B (le_max_of_le_left (le_max_right ..)))
    have p := (demand% front) j rack γ w l
    have wave (C : j.Coil) (s : Drop.Sound C) : WaveSolver j γ C :=
      Waves.solver w p.coeff l s
        ((demand% Path.solveClear) j γ C (rate 1 (le_max_right ..)) s)
        r (demand% Ep.bendZones)

    exact ⟨w, p, l, wave, wave 0 ((demand% Drop.sound_zero) _)⟩

theorem ready_rough :
    Usually (∃ A : ℝ, ∀ j : Job, j.rough →
      ∀ γ : ℋ ℝ, j.Rate γ A → Ready j γ) := by
  generic e =>
    obtain ⟨A, h⟩ := demand% ingredients
    have := demand% ladder
    refine ⟨A, fun j hj γ r => ?_⟩
    have p := h j (Rack.rough hj) γ r
    have w := r.toWeight
    exact ⟨w, p.toForward, rough_step hj p.toForward p.single (p.refund hj)
      ((demand% rough_slow) j hj γ w p.small)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
