module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Backlash
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.BackChain

/-! Backlash closure. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Concerto

theorem backlashAPI : BacklashAPI := by
  intro E w v C S t ready bp g hp
  have h := C.slide (hp := hp) bp g ready
  exact ⟨h.slid, fun fast => h.cuts.tame.mp (h.achieved fast.1 fast.2), h.reach⟩

end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
