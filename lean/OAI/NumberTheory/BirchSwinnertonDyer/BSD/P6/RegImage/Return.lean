module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Reg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Backlot

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Ledger.Woven
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Underwrite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Access

/-!
# Path presentation of regulator classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate

theorem return_backlot_le (E : EC ℚ) (m : ℕ) (hm : 2 ≤ m) :
    PathMark.backlot E m ≤ reg E m := by
  obtain _|n := m
  · omega
  rw [reg_range E n (by omega)]
  exact Ledger.has_K _ (by omega)

theorem return_ticket (E : EC ℚ) (m : ℕ) (hm : 2 ≤ m) {U : Cord meshQ} {i p}
    (h : (E.qp.cordOne.twist m).SeqQ U (Cord.unit meshQ) i p)
    (mem : h.cls ∈ reg E m) :
    U.Honest ∧ ∃ d, Nonempty (PathMark.Ticket U p d) := by
  obtain _|n := m
  · omega
  have hn : 1 ≤ n := by omega
  rw [reg_range E n hn] at mem
  have hu := Ledger.honest _ h mem
  refine ⟨hu,PathMark.motion E (n+1:ℕ) h hu ?_⟩
  exact Ledger.woven _ hn h mem

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
