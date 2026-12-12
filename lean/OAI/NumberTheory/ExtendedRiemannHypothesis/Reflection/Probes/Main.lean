module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonMain

/-! # Radial probe rules -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

/-- Radial probes for finite tensors, given the upstream finite-read and
mask laws. See `Reflection.Probes.API` for the statement. -/
public theorem rulebook [FiniteRead] [Mask.Law] : Rulebook := by
  intro q hq J E hE hne T
  obtain ⟨D, hD⟩ := exists_tariff J T
  exact D.extend hD

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
