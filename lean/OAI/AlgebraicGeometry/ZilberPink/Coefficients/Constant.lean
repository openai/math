module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ConstantHodge

/-!
# Constant coefficient in weight zero
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Coeff

variable (H : Hall) (n : Type) [DecidableEq n] [Fintype n]

def plain : Coeff H n where
  toArithmeticSystem := .powers 2 H n 0
  w := 0
  grade _ := 0
  P _ := 1
  B := OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairing (fun _ => 0)
  J := 1
  c := 1
  omega := 0

lemma plain_shift (s t e) : (plain H n).shift s t e = 1 := rfl

lemma plain_tr (s t r) : (plain H n).tr s t r = 1 := by
  change (ArithmeticSystem.powers _ _ _ _).tr .. = _
  rw [ArithmeticSystem.powers_tr, zpow_zero, map_one]

lemma plain_Q : (plain H n).B.Q = 1 := by
  simp [plain, OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairing, OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix]

lemma plain_L : (plain H n).B.L = 0 := by
  simp [plain, OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairing]

lemma plain_good : (plain H n).Good where
  P_eq s t e := by rw [plain_shift, map_one, one_mul]; rfl
  anti s := by
    unfold flag; change OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal _ _ (push 1 _)
    rw [push_one]
    exact HodgeBounds.Dummy.polarized_dot
  sign := by rw [plain_Q]; simp [plain]
  pol s := by rw [plain_Q]; simp [plain]
  integral := ArithmeticSystem.powers_integral
  bettiIntegral := ArithmeticSystem.powers_betti
  fits g i j := by
    have : (plain H n).omega.map g.hit = 0 := Matrix.ext fun _ _ => map_zero g.hit
    rw [this, mul_zero]
    exact hasDerivAt_const ..
  griff _ _ _ := rfl
  moderate := by intro X _ _ _ x _ _ g _; exact Growth.pair_const 1

end Coeff

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
