module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.KIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Common

@[expose] def Coeff.Geometric (A : Coeff) : Prop :=
  ∃ (Y : GS ℚ) (a : Shape) (M : OneMotive Y a),
    Y.IsSplitSemiAV ∧ Nonempty (A.KIso M.cof)

variable {A : Coeff}

theorem Coeff.isLow_iff : A.IsLow ↔ A.Effective ∧ A.Geometric := by
  rfl

theorem Coeff.IsLow.geometric (h : A.IsLow) : A.Geometric :=
  (Coeff.isLow_iff.mp h).2

theorem Primary.Low.geometric {V : Primary} (h : V.Low) : V.obj.Geometric :=
  Coeff.IsLow.geometric h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
