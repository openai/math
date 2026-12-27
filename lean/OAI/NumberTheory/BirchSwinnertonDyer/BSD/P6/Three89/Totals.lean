module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Ranks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Heights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Periods
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa

/-! # The RHS in the leading-coefficient formula -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common

private lemma tam (d) (v) : (C d).tamagawa v = 1 := tamagawa d v

lemma expand {d : ℤ} (tor : (C d).torsCount = 1) :
    (C d).B = (C d).period * (C d).regulator * Nat.card (C d).Sha := by
  simp [AV.B, (C d).dual_torsCount, tor, tam]

lemma lowerE : 1.2936 / 2 < E.period * E.regulator := by
  nlinarith [periodE, regE]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
