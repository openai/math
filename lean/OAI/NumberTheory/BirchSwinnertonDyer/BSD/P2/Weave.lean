module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Walk

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AssemblyRestrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Provider
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Initialize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Provide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Stitch.Stitch

/-! Output with provenance before detection. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

theorem available_reference {ι : Type}
    (u : Factorial) (P : ι → Pencil) [∀ i, (P i).IsArith] (fit : ∀ i, (P i).Fit)
    (a : ι → ℚ) (ha : ∀ i, 0 < a i)
    (j : ι) (hj : P j = Pencil.line) :
    ∃ (A : Arith.{0}) (_ : Shifts A) (_ : Provider A) (_ : ChainComplete A)
      (T : Tape A) (_ : T.Good) (J : T.Jets P), J.Valid u a ∧ J.Clones := by
  exact Assembly.Stitch.available Primary.specialist_package u P fit a ha j hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
