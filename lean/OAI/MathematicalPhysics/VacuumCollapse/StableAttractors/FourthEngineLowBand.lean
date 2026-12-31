module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineStarJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

-- internal

/-!
# Low nominal jet estimates

Downstream both of filling and of the low-pass metric. Settings
`frozenStar` are nominal throughout. In particular we do not reread at
the low metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section
open scoped Tactic.Generic
open Ep.JetEst -- internal

open ER Ep

/-- Any fixed regular expression at the low jet. -/
theorem ER.Inp.VReg.jetZero
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : Inp ℝ → F} (hf : Inp.VReg f) {ε : ℝ} (hε : 0 < ε) :
    Usually ((workV 55).Band (root/8) Ep.z ε
      (fun x => f (frozenStar.input g0 x))) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Lab := demand% Lab.usually
    exact ((demand% rate hf).band Lab.low).mono (Nat.div_le_self _ _) le_rfl
      (demand% outLoss_lt hε).le

/-- Reduced, gauge, and Einstein residuals stay tiny at low frequency. -/
theorem Ep.low_nominal :
    Usually (
      (workV 55).Low (root/8) (-50*theta) (frozenStar.F g0) ∧
      (workV 55).Low (root/8) (-50*theta) (frozenStar.C g0) ∧
      (workV 55).Low (root/8) (-50*theta) (frozenStar.ein g0)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Lab := demand% Lab.usually
    exact ⟨Lab.lowF, Lab.lowC, Lab.lowEin⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
