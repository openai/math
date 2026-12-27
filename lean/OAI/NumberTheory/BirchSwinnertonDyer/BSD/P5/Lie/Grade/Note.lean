module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Action


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open Common Hodge P4

variable (p : Nat.Primes)

@[no_expose] def note : Primary.tate.dR p :=
  -(P6.SampleSeed.tate.bp 0 p ())

lemma col_note :
    Periods.col p (note p).val () = -(BDR.t p)⁻¹ := by
  change -P6.SampleSeed.tate.cp 0 p () () = _
  simpa using congrArg Neg.neg (P6.SampleSeed.cp_tate 0 p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
