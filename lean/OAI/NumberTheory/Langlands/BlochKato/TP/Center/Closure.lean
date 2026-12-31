module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Center.API
public import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion
import OAI.NumberTheory.Langlands.BlochKato.TP.Center.Package
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.TapeAPI.StageClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Canning
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Closure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Center

open scoped ED.Standard

theorem api [Serre.Available.{0}] [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelContact] : API := by
  have := TapeAPI.proved
  have := Spike.canAPI
  exact @package _ _ _ _ _ _ (@Join.pathAPI _) @Script.Eval.api

end OAI.NumberTheory.Langlands.BlochKato.TP.Center
