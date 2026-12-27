module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Clearance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Signed


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common Interpolation

@[expose] public def Value (X : EC ℚ) (r : ℕ) (c : ℝ) : Prop :=
  analyticOrderAt X.entireL 1 = r ∧ iteratedDeriv r X.entireL 1 / r.factorial = c

private lemma value {d : ℤ}
    (h : Goal (C d)) (tor : (C d).torsCount = 1) (hs : Nat.card (C d).Sha = 1) :
    Value (C d) (C d).rank ((C d).period * (C d).regulator) := by
  simpa only [Value, expand tor,hs,Nat.cast_one,mul_one] using h.coefficients

public theorem valueE : Value E 2 (E.period * E.regulator) := by
  rw [←rankE]
  exact value via_quotient generatesE.card shaE

public theorem valueF0 : Value F0 0 (Real.sqrt 2 * F1.period) := by
  simpa only [rankF0,periodF0,regF0,mul_one] using value calibration.1 generatesF0.card shaF0

public theorem valueF1 : Value F1 1 (F1.period * F1.pairing R R) := by
  rw [←rankF1, ← regF1]
  exact value calibration.2 torsionF1 shaF1

public theorem exactF0 : F0.entireL 1 = (Real.sqrt 2 : ℂ) * F1.period := by
  simpa using valueF0.2

public theorem exactF1 :
    F1.entireL 1 = 0 ∧ deriv F1.entireL 1 = (F1.period:ℂ) * F1.pairing R R := by
  constructor
  · by_contra h
    have hz := F1.analyticRank_eq_zero.mpr h
    rw [calibration.2.1,rankF1] at hz
    contradiction
  · simpa using valueF1.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
