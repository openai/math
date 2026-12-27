module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Reg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Return
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket.Whole

/-!
# Surjective bounded path presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate

theorem ticket (E : EC ℚ) (m : ℕ) (hm : 2 ≤ m) {U : Cord meshQ} {i p}
    (h : (E.qp.cordOne.twist m).SeqQ U (Cord.unit meshQ) i p)
    (mem : h.cls ∈ reg E m) :
    ∃ S : PathMark.Ticket U p (2*m-1), Function.Surjective S.t := by
    obtain ⟨hu,d,⟨T⟩⟩ := return_ticket E m hm h mem
    exact T.upgrade E m hm h hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
