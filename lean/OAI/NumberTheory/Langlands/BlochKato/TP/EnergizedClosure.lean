module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Energized
public import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Ignite
import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Sealing
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TowerPacketsProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.IntegralAPI.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Center.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TowerBridgeClosure
import OAI.ArithmeticGeometry.Langlands.LAND.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.TowerClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.FormationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.ED.Standard
import OAI.NumberTheory.Langlands.ED.StandardCode.CodeClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # Tower launch pad, energy closure -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticGeometry.Langlands FundamentalCurve

open scoped ED.Standard
open scoped ED.StandardCode

public theorem energized : Energized := by
  have := Peak.proved
  have := HaveTower.proved
  have := enoughLocal
  have := haveEdgeCosts
  have := Studio.towerZeros
  have := Studio.towerPackets
  have := Edges.IntegralAPI.proved
  exact ignite LAND.safeRegion EnoughLocal.finiteTail Center.api
    Spec.support Pad.formation (Spike.sealAPI Edges.IntegralAPI.test) Script.api

end OAI.NumberTheory.Langlands.BlochKato.TP
