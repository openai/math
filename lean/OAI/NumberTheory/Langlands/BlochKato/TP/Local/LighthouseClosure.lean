module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.LighthouseTheorem
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Project
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.RFinish
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Closure

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

theorem lighthouseTheorem : LighthouseTheorem := by
  have h : RTheorem := rFinish JS.jsTheorem
  intro K _ _ _ _ _ _ _ _ _ receipt S ready G C L reachable
  refine ⟨h receipt S ready L reachable, ?_⟩
  intro p hp
  have beacon : Near.Beacon (L.gleam p) := ⟨h receipt S ready L reachable p, ready.toPrimed⟩
  exact ⟨beacon.detect, beacon.horizontal, beacon.projection, beacon.plateau⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
