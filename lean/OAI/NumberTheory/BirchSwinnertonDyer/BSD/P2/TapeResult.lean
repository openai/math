module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Result

/-! Output with detection and full provider provenance. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

public theorem tape_reference {ι : Type}
    (u : Factorial) (P : ι → Pencil) [∀ i, (P i).IsArith] (fit : ∀ i, (P i).Fit)
    (a : ι → ℚ) (ha : ∀ i, 0 < a i) :
    ∃ (A : Arith.{0}) (_ : Shifts A) (_ : Provider A) (_ : Good A)
      (T : Tape A) (_ : T.Good) (_ : T.Detection) (J : T.Jets P),
      J.Valid u a ∧ J.Clones := by
  exact tape_reference_aux u P fit a ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
