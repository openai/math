module
public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation

/-!
# Frobenius trace law for crossing rotations
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

/-- The rotation system realizes the indicated traces. -/
def Rotation.Trace {B : EvalBase} {G : QGroup} (R : Rotation B G) (a : Nat.Primes → ℤ) : Prop :=
  ∀ p : B.good, ∀ ω, 2 * Real.sqrt p.val.val * (R.h p ω : ℍ).re = a p

end OAI.NumberTheory.BSD.RADCOM
