module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineStarJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Estimates for nominal jet expressions after tuning

Full high reserve at tiny cap; separate soft cap on sensor patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.VReg

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic
open Ep.JetEst -- internal

open Ep ER

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : Inp ℝ → F}

/-- Any fixed regular expression; thus also derivatives on jet space to
any fixed order. -/
theorem jetStar' (hf : Inp.VReg f) {ε : ℝ} (hε : 0 < ε) :
    Usually ((workV 55).Band root (2*Ep.p) ε (fun x => f (Ep.jetStar x))) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Lab := demand% Lab.usually
    exact ((demand% rate hf).band Lab.star).grow (demand% outLoss_lt hε).le

/-- Also packaged for clients using the slightly wider cap. -/
theorem jetStar (hf : Inp.VReg f) {ε : ℝ} (hε : 0 < ε) :
    Usually ((workV 55).Band root (4*Ep.p) ε (fun x => f (Ep.jetStar x))) := /-impl-/
  (hf.jetStar' hε).mono fun h => h.widen (by
    have hp : 0 < Ep.p := Epoch.tiny_pos _
    linarith only [hp])

theorem jetStar_patch (hf : Inp.VReg f) {ε : ℝ} (hε : 0 < ε) :
    Usually ((View.of K readPatch).Band 0 Region.interior.soft ε
      (fun x => f (Ep.jetStar x))) := /-impl-/
  Lab.usually.mono fun _ => (Lab.patchBand hf).grow hε.le

theorem jetStar_lip (hf : Inp.VReg f) {ε : ℝ} (hε : 0 < ε) :
    Usually (∀ {x : ℋ (X 4)}, Ev (x ∈ work 55) → ∀ {j : ℋ (Inp ℝ)} {c : ℝ}, c ≤ -2*ε →
      K.Bd c (j - Ep.jetStar x) →
      Ev (Inp.Good j) ∧ K.Bd (c+ε) (f j - f (Ep.jetStar x))) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Lab := demand% Lab.usually
    have hr := demand% rate hf
    have hl := demand% outLoss_lt hε
    intro x hx j c hc hd
    have hu := Lab.star.at_point x hx
    have hc' : c < 0 := by linarith only [hε, hc]
    exact ⟨(hu.step hd hc').good, (hr.diff_bd hu hd hc').mono (by gcongr)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.VReg
