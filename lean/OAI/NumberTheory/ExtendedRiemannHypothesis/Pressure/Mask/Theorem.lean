module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Proof
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Proof

/-!
# The mask law
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

/-- Lower and upper pressure bounds for masks. -/
public theorem law : Law := @law_of_bose Bose.law

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
