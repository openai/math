module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticPhase
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.FieldData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PairingDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Triple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Exact


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic

open Common P6.Three89

attribute [local instance] qAlg

private theorem data : Triple E F0 F1 ∧ Prices F0 F1 F1.period (F1.pairing R R) := by
    exact ⟨triple,
      lt_trans (by norm_num) periodF1, lt_trans (by norm_num) heightF1.1,
      exactF0, exactF1⟩

/-- Exact twisted derivatives and phases. -/
public theorem four_exact (ι : H →ₐ[ℚ] AlgebraicClosure ℚ) :
    Four ι (F1.traceKernel H) F1.period (F1.pairing R R) :=
  data.1.four_price data.2 ι

/-- Values for the twists of the elliptic curve itself. -/
public theorem value_exact (ι : H →ₐ[ℚ] AlgebraicClosure ℚ) (j : Five) :
    ∃ f, Continues f (F1.twistEuler 1 (rep ι j)).L ∧
      f 1 = if j = 0 then 0 else c j * F1.period := by
  obtain ⟨f,s,t,-⟩ := data.1.values data.2 ι j
  exact ⟨f,s,t⟩

public theorem phase_exact :
    BSDSpec.Quintic.Phase fieldData (F1.traceKernel H).spec F1.period (F1.pairing R R) := by
  obtain ⟨ι⟩ := embedding
  exact (four_exact ι).spec

/-- The derivative over H. -/
public theorem over_lead [NumberField H] [Places H] :
    HasLead (F1.bc (algebraMap ℚ H)).euler.L 1
      (80/121 * (F1.period:ℂ)^5 * F1.pairing R R) :=
  data.1.over_price data.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
