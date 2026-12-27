module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Sill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.LightAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Calibration

/-! # Calibration: quotient arrows -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open Common P4 P4.Spec BSDSpec.Libra
variable {C : Context} (B : Bead C)

@[instance_reducible]
def lamp : Lamp ((sill B).span double) where
  B := sand C (B.S 2)
  L := sand C (B.S 1)
  q {n} _ := qDust C (B.flame (width n))
  s := qDust C B.shortS.rational
  α z := qDust C (B.alpha z 2)
  α₁ z := qDust C (B.alpha z)

@[instance_reducible]
def lyra (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ Y.Lie) :
    Lyra (lamp B) ((sill B).span Y.primary) ι where
  π {n} _ i := qDust C (B.spark Y b (width n) i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
