module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

-- internal

/-!
# Sharp tests and their magnification

Naming the gain for a sharp delivery test. We can magnify such a
variation onto the clean ball by this factor, for instance in applying
the planner.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER

variable [Epoch]

/-- Magnification of sharp variations onto the clean ball. -/
@[expose] def planGain : ℋ ℝ := K.val ^ (uBudget - 0.061)

/-- Sharp test class in actual amplitude units. -/
@[expose] def SharpTest (h : ℋ TenF) := Clean (planGain • h)

variable {h : ℋ TenF}
local notation "u" => uBudget - 0.061

theorem planGain_mag : K.Mag u planGain := /-impl-/ K.pow_mag _

theorem inv_planGain : K.Bd (-(u)) planGain⁻¹ := /-impl-/ planGain_mag.inv.bd

theorem planGain_ne [Cur] : planGain ≠ 0 := /-impl-/ (Real.rpow_pos_of_pos K.pos _).ne'

theorem planGain_cancel [Cur] {E : Type} [AddCommMonoid E] [Module ℝ E] (x : E) :
    planGain⁻¹ • planGain • x = x := /-impl-/ inv_smul_smul₀ planGain_ne _

namespace SharpTest
open scoped Price

theorem actualBand (hh : SharpTest h) : (workV 20).Band Ep.root 0.05 (-(u)) h := /-impl-/ by
  simpa only [Pi.smul_apply, planGain_cancel, add_zero] using (Clean.band hh).const_smul inv_planGain

theorem coarse (hh : SharpTest h) : (workV 20).Band 0 1 (-(u)) h := /-impl-/
  (hh.actualBand.lower (Nat.zero_le _)).widen (by norm_num)

theorem ok [Ladder] (hh : SharpTest h) : (workV 20).Band 0 1 (-10) h := /-impl-/
  hh.coarse.grow (by price only)

end SharpTest

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
