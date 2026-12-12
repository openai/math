module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Law

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Paired
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Envelope

/-!
# The phase and envelope laws

Unconditional proofs. The laws are classes so that applications can take
them as parameters instead of importing all the proofs at once.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- Phase reduction along tag certificates. -/
public theorem phaseLaw : PhaseLaw :=
  @phaseLaw_of_paired Mask.law (@pairedLaw Mask.law)

/-- Asymptotic thermal-cold comparison via tag covers. -/
public theorem envelope : EnvelopeLaw :=
  @envelopeLaw Mask.law phaseLaw

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
