module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cargo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Access


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Limits Depth P3.Paired P3.Vol OpenPort

variable {B : Basin} (d : Datum B) (p : Port)

/-- Long analytic recurrence on invariant coefficients. -/
noncomputable def longYAdd (d : Datum B) (p : Port) :
    Entries p.S ⥤+ Pair (EntCat (Ban ℂ B.R.P.up)) ℤ := by
  exact pairAdd (cargo B p) (InkCat.entMinors d)

abbrev longY := (longYAdd d p).obj

variable {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]

theorem longY_compare
    (H : EntCat (Ban ℂ B.R.P.up) ⥤ D) [H.Additive] (n : ℤ) :
    Nonempty (View (coho H n) (analyticY d p.S p.guarded) (longY d p)) := by
  exact by
    unfold analyticY analyticYAdd
    rw [analyticLiftAdd_eq,← ledger_minors]
    exact Cargo.compare B p (InkCat.entMinors d) H n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
