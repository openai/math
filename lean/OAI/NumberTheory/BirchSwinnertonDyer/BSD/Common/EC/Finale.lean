module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Signed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Backlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.ChipEll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem.Arch


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 P6.Esis

theorem glistens (E : EC ℚ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : OneTwin E.qp (n+1), T.seq.cls ∈ PathMark.backlot E (n+1) ∧
      ∃ y S, ∃ (L : T.Link), E.Vane ((-1)^n) y ∧ E.dues S (-(n:ℤ)) ≠ 0 ∧
        E.Signed y n S (L.mark (E.coordinates n)) ∧ (L.mark (E.coordinates n)).BK := by
    obtain ⟨_,_,_,hne,h⟩ := Anthem.delivered E n hn
    obtain ⟨T,rfl,L,hx⟩ := h.twin
    exact ⟨T,h.presents.1,_,_,L,h.vane,hne,hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
