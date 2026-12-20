module

public import OAI.NumberTheory.BSD.C08.Rot
public import OAI.NumberTheory.BSD.AnalyticInput

/-!
Frobenius trace of rotations at all evaluations.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits.EC MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.Rot

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup}

def Trace (R : Rot V G) (E : Geo) : Prop :=
  ∀ (p : pr) e, 2 * Real.sqrt p.val.val * (R.h p e : ℍ).re = frobTrace E p

theorem Trace.ae {R : Rot V G} {E} (h : R.Trace E) (p : pr) :
    ∀ᵐ g ∂(R.mu p), 2 * Real.sqrt p.val.val * ((g : G) : ℍ).re = frobTrace E p := by
  have hr : Continuous fun g : G => 2 * Real.sqrt p.val.val * (g : ℍ).re :=
    continuous_const.mul (Quaternion.continuous_re.comp (by fun_prop))
  unfold mu
  exact (ae_map_iff (R.meas p).aemeasurable
    (measurableSet_eq_fun hr.measurable measurable_const)).mpr (.of_forall (h p))

end OAI.NumberTheory.BSD.Rot
