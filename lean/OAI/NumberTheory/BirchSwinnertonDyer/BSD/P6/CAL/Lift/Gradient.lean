module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin.Cross

/-!
# Derivative via theta lift

The theorem `crossing` shows that `E.entireL * F.entireL` vanishes at 1.
Rankin unfolding and integration by parts express its derivative there
in terms of the Green function at `cm`.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter UpperHalfPlane
open scoped Topology Real ComplexConjugate ModularForm MatrixGroups
attribute [local instance] seven_prime
open Common

theorem crossing (E F : EC ℚ) (hc : E.conductor = 32)
    (he : ∀ n, Even n → E.an n = 0) (hd : E.form ∣[(2:ℤ)] deck = -E.form)
    (ht : ∀ n, F.an n = quadraticChar (ZMod 7) n * E.an n)
    (A H : ℝ) (ha : 0 < A)
    {h G} (hh : Shadow (4 * (π:ℂ)^2 * (-32) / A) E.form h)
    (hg : Peals G) (hval : G cm = 4 * H) :
    HasDerivAt (fun z => E.entireL z * F.entireL z)
      ((A:ℂ) / (2 * (Real.sqrt 7 : ℝ)) * H) 1 ∧
      E.entireL 1 * F.entireL 1 = 0 := by
  exact Rankin.crossing E F hc he hd ht A H ha hh hg hval

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift
