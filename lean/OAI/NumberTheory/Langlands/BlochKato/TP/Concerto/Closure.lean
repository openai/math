module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.API
import OAI.NumberTheory.Langlands.BlochKato.TP.Ready
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Finite
import OAI.NumberTheory.Langlands.BlochKato.TP.Recover

/-! Concerto API closure. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Concerto

theorem apiCall : APICall := by
  intro E w C
  exact {
    decay h := C.costGear_decay h
    reflect h := C.horizontal_reflect h
    ready := C.ready_of
    finite := C.finite_of
    insertVertex := C.recover_of_boost
  }

end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
