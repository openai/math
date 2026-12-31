module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Release
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryProof
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingularClosure

/-!
# Closure: Full directed price theorem (measurements:D:prices, measurements:D:rules)
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith

theorem directed_prices {B : Base} [Full B.R] (ho : B.Ordinary)
    (sep : Separating B.R.N) (F : LField) :
    Release B F := by
  have : OrdinaryPricesAPI := ordinaryPricesAPI
  have : OC.BaseAPI := OC.baseAPI
  have : B.Regular := OC.BaseAPI.regular ho
  exact release_of ho ⟨inferInstance,sep⟩ F this OC.pathAPI (inj_placesOf F) (by infer_instance)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
