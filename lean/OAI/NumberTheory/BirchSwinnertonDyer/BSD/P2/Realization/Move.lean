module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory P3.Support Probe

variable (R : Realization)

theorem finiteSupport_move (m : ℕ) [NeZero m] (g : R.Γ) {s} {x}
    (hx : x ∈ R.finiteSupport m s) :
    (R.modAction m).endPerm g x ∈ R.finiteSupport m (R.axis g '' s) := by
    rw [finiteSupport, Contract.eq_relations] at hx ⊢
    change (R.program.system m _).Good (Digits.picture (Digits.moveAt g x))
    rw [← Digits.move_picture]
    exact R.program.system_move g hx

theorem realSupport_move (g : R.Γ) {s} {x} (hx : x ∈ R.realSupport s) :
    R.archAction.operPerm g x ∈ R.realSupport (R.axis g '' s) := by
    rw [Contract.eq_realSupport] at hx ⊢
    exact R.program.real_move g hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
