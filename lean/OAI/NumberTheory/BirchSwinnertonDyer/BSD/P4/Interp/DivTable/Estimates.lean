module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Criteria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable.Windows


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable

open BSD.P2

variable {T : Tower} {U S : DivTable T} {m : ℕ+} {w : ℚ} {M : ℕ}

theorem Windows.criteria {K : Type} [NormedField K] [CompleteSpace K]
    [IsAlgClosed K] [RegularField K] {σ : Qbar →+* K} {β : ℝ}
    (h : U.Windows S m σ M β)
    (hs : S.Branch) (hu : U.Paired) (hw : 0 < w)
    (x : AbsoluteValue Qbar ℝ) (hx : ∀ z, ‖σ z‖ = x z) :
    U.Criteria S m w σ x M β := by
  exact h.criteria_impl hs hu hw x hx

theorem AllWindows.criteria {B : Pole} (h : U.AllWindows S m M B)
    (hs : S.Branch) (hu : U.Paired) (hw : 0 < w) :
    U.GlobalCriteria S m w M B := by
  exact h.criteria_impl hs hu hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable
