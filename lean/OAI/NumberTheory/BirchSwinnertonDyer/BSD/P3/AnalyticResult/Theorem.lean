module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Evaluates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Costs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Drift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid.Dyadic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Occupancy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Restore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Sector

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult

open BSDSpec.Ports.Appendix
open P4.Spec WaterProof

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} (q : B.Privacy)

private theorem toolkit : Toolkit sectorConstants (gChamber q) (spray q) where
  real := detRules q
  complex := detRules q
  disk := diskRules q
  sector := sectorRules q
  occupancy := occupancy q
  drift := drift q
  pv := result q
  evaluates := evaluates q
  volume := ⟨_, _, _, _, _, BridgeGrid.dyadic q ℝ, BridgeGrid.dyadic q ℂ,
    BridgeGrid.realCompatible q, center q⟩

public theorem academy : Academy (gChamber q) (spray q) :=
  ⟨_, toolkit q⟩

public theorem analytic : BSDSpec.Ports.Appendix.Analytic := by
  refine ⟨restore, sectorConstants, fun T => ?_⟩
  obtain ⟨P, _, B, h⟩ := Spec.fromSite T
  exact ⟨_, _, _, _, h, toolkit (⊤ : B.Privacy)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
