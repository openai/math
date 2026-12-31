module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Route
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board

-- internal

/-!
# Gate and print cases of `Visits`

A visited vertex can only be the birth gate or the wire/print destination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

set_option autoImplicit false

public section
noncomputable section

open scoped EvRW

open Ep

variable [Epoch] {p : ℋ Port} {i j : ℋ ℤ} {g : ℋ Addr} {late : ℋ Bool}

lemma visit_gate (h : Ev (Visits p i (.gate g) j)) :
    (Ev (g = p.gate) ∧ Ev (j = i)) ∨
    (Ev (g ≠ p.gate) ∧ Ev (board.IsWire p) ∧ Ev (g = (board.dst p).gate) ∧
      Ev (j = i + board.shift p)) := /-impl-/ by
  simp only [← Ev.and_iff, ← Ev.or_iff]
  evt [h]
  obtain ⟨ha, hb⟩ := h
  simp only [Port.birth, Vertex.gate.injEq] at hb
  split at hb
  · exact .inl ⟨‹_›, hb⟩
  · rename_i hd
    obtain ⟨hw, hg⟩ := (Board.at_gate.mp ha).2.resolve_left hd
    exact .inr ⟨hd, hw, hg, sub_eq_iff_eq_add.mp hb⟩

lemma visit_print (h : Ev (Visits p i (.print late) j)) :
    Ev (board.Prints p late) ∧ Ev (j = i) := /-impl-/ by
  rw [← Ev.and_iff]
  evt [h]
  have hg := Board.at_print.mp h.1
  exact ⟨hg, by simpa [Port.birth, Board.shift_of_print hg.2] using h.2⟩

lemma visit_gated [GoodDucts] (h : Ev (Visits p i (.gate g) j)) :
    Gated (duct p i) (sillAt g j) := /-impl-/ by
  have good := GoodDucts.good i (h.mono fun h => h.1.1)
  rcases visit_gate h with ⟨he, hj⟩ | ⟨-, hw, he, hj⟩ <;> evrw [he, hj]
  · exact good.at_birth
  · exact good.at_dst hw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
