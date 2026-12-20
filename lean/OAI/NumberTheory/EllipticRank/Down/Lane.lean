module
public import OAI.NumberTheory.RankCircuits.Torque.Game.Jitter

@[expose] public section

namespace OAI.NumberTheory.RankCircuits
open NSA Igneous Growth

instance : Testable (HFin pencilWidthN) := by
  rw [testable_iff_card,hcard_hFin]
  trop
