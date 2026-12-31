module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.RibbonAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.RibbonTest

/-!
# Section comparison bridge principle

Closure of outer D1. Only API assumptions as stated.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

public theorem ribbonAPI (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] : RibbonAPI K := by
  intro A a b ch S J y j out Z p p' _ _ T T' tw s s' r r' h h'
  obtain ⟨R,_⟩ := Rungs.extend (K := K) y Set.countable_empty
  obtain ⟨g⟩ := Duo.duet a b ch tw s s' R
  exact g.compare s.safe j out h h'

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
