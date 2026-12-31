module

public import OAI.ArithmeticGeometry.Langlands.LAND.SafeRegion.API
import OAI.ArithmeticGeometry.Langlands.LAND.Finish
import OAI.ArithmeticGeometry.Langlands.LAND.CertificateClosure
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Supply
import OAI.ArithmeticGeometry.Langlands.LAND.LocalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LandClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RegionClosure
import OAI.NumberTheory.Langlands.RepeatClosure
import OAI.NumberTheory.Langlands.LMS.RevalueClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists

/-!
# Safe region
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands ArithmeticIntersections

open Measurements.Directed

theorem safeRegion [Serre.Available.{0}] : SafeRegion := by
  have := LMS.completionTheory.{0}
  have := repDescent.{0}
  obtain ⟨t, ht, tc⟩ := certSupply
  obtain ⟨s, cs, start, build⟩ := Sep.dormantAPI t ht
  refine ⟨s, cs, start, ?_⟩
  intro C _ _ _ _ _ ok
  obtain ⟨⟨J, tJ⟩, R, full, v, e, F, ex, lf, pe, win⟩ := build C ok
  refine ⟨⟨J,tJ⟩, fun d => ?_⟩
  have := mountainAPI
  exact MountainAPI.extract (shines
    (localAPI J e F tJ ex lf pe (Geometry.supply (tc _ win d))))

end OAI.ArithmeticGeometry.Langlands.LAND
