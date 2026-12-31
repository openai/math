module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Promising
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.EnergizedClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.IntegralAPI.Closure
import OAI.NumberTheory.Langlands.ED.StandardCode.CodeClosure
import OAI.NumberTheory.Langlands.ED.Standard

/-! Closure of PAD using canonical ED. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped ED.Standard
open scoped ED.StandardCode

public theorem pad : PAD := by
  have := Edges.IntegralAPI.proved
  have := Launch.launchAPI
  obtain ⟨c, p, B, v, T, v', w, s, a⟩ := energized
  refine ⟨c, p, B, v, T, v', w, ?_⟩
  exact fun χ hr hs sp => Launch.LaunchAPI.launch _ χ hs sp s (a χ hr hs)

end OAI.NumberTheory.Langlands.BlochKato.TP
