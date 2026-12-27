module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Reg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Backlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Pathed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Return
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Ticket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Redemption

/-!
# Paths for regulator classes

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate

variable (E : EC ℚ) (m : ℕ)

theorem backlot_le_reg (hm : 2 ≤ m) :
    PathMark.backlot E m ≤ reg E m := by
  exact return_backlot_le E m hm

theorem honest_reg (hm : 2 ≤ m) {U : Cord meshQ} {i p}
    (h : (E.qp.cordOne.twist m).SeqQ U (Cord.unit meshQ) i p)
    (mem : h.cls ∈ reg E m) :
    U.Honest := by
  exact (return_ticket E m hm h mem).1

theorem pathed_reg (hm : 2 ≤ m) {U : Cord meshQ} {i p}
    (h : (E.qp.cordOne.twist m).SeqQ U (Cord.unit meshQ) i p)
    (mem : h.cls ∈ reg E m) :
    PathMark.Pathed U p := by
    obtain ⟨T,_⟩ := ticket E m hm h mem
    exact T.pathed (honest_reg E m hm h mem)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
