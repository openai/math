module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Gate points as shifted seat centers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

variable [Epoch]

lemma SeatSpecs.gate_pt [Cur] {C : ℝ} (h : SeatSpecs C)
    {a : Addr} (ha : a ∈ board.gates) (i : ℤ) :
    gatePt a i = (seat a).x + X.cons (mark i) 0 := by
  rw [gatePt, ← h.time ha]
  simpa only [add_zero, X.cons_tail] using
    X.cons_add ((seat a).x 0) (mark i) (X.tail (seat a).x) 0

lemma Seated.gate_pt (h : Seated) {a : ℋ Addr} (ha : Ev (a ∈ board.gates)) (i : ℋ ℤ) :
    Ev (gatePt a i = (seat a).x + X.cons (mark i) 0) := by
  obtain ⟨_, _, specs⟩ := h.specs
  exact (specs.and ha).mono fun h => h.1.gate_pt h.2 i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
