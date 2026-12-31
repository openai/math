module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEvent
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEvent

-- internal

/-!
# Vertex epoch convention

Exact event and clock period laws.
At the print vertex the expression at epoch `i` is also
`fromPrint b i 0` in use (when `PrintExact` holds, by its `from_shift`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section
public section

variable [Epoch] [Cur]

theorem event_gate (g : Addr) (i : ℤ) : event (.gate g) i = (sillAt g i).x := /-impl-/ Eq.refl _

theorem event_print (b : Bool) (i : ℤ) :
    event (.print b) i = fromPrint b 0 0 + X.cons (mark i) 0 := /-impl-/ Eq.refl _

theorem vertexTime_eq (v : Vertex) (i : ℤ) : vertexTime v i = event v i 0 := /-impl-/ Eq.refl _

theorem vertexClock_gate (g : Addr) (i : ℤ) :
    vertexClock (.gate g) i = (sillAt g i).clock := /-impl-/ Eq.refl _

theorem vertexClock_print (b : Bool) (i : ℤ) :
    vertexClock (.print b) i = fun x => x 0 := /-impl-/ Eq.refl _

theorem event_add (v : Vertex) (i j : ℤ) :
    event v (i+j) = event v i + X.cons (mark j) 0 := by
  cases v with
  | gate => rw [event_gate, event_gate, sillAt_add]; rfl
  | print =>
    rw [event_print, event_print, mark_add, add_assoc, ← X.cons_add, add_zero]

theorem vertexTime_add (v : Vertex) (i j : ℤ) :
    vertexTime v (i+j) = vertexTime v i + mark j := by
  rw [vertexTime_eq, vertexTime_eq, event_add]
  rfl

theorem vertexClock_add (v : Vertex) (i j : ℤ) (x : X 4) :
    vertexClock v (i+j) (x + X.cons (mark j) 0) = vertexClock v i x + mark j := by
  cases v with
  | print => rw [vertexClock_print, vertexClock_print]; rfl
  | gate => rw [vertexClock_gate, vertexClock_gate, sillAt_add, Sill.clock_shift]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
