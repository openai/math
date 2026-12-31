module

public import OAI.NumberTheory.Langlands.BlochKato.Headlines
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure

import OAI.NumberTheory.Langlands.BlochKato.ScalarProof
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.ArithmeticGeometry.Langlands.FiltrationClosure
import OAI.NumberTheory.Langlands.BlochKato.CentralLocalClosure
import OAI.NumberTheory.Langlands.BlochKato.MixedClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.BlochKato.UpperRat.UpperClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.AnniversaryLowerClosure
import OAI.NumberTheory.Langlands.Period.Canonical.DualityClosure
import OAI.NumberTheory.Langlands.GeoProof
import OAI.NumberTheory.Langlands.FRep.LocalFrob
import OAI.NumberTheory.Langlands.FRep.Geom

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticGeometry.Langlands

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance]
  geoAPI AnalyticOrders.proved FRep.indFrobAPI FRep.indGeomAPI
  weightFiltrationTheory centralLocal mixedDefect

public theorem scalarBasics : ScalarBasics := by
  exact products_of_analytic.basics

public theorem upperRat : UpperRat := by
  exact UpperRat.proved

public theorem lowerRat : LowerRat := by
  exact TP.Solo.anniversaryLower

public theorem upper_central : CentralWith (· ≤ ·) := by
  exact RatAllWith.centralWith
    (RatWith.ratAllWith le_rfl (fun x y => add_le_add x y) upperRat.ratWith)

public theorem upper_mixed : AllOrdersWith (· ≤ ·) := by
  exact upper_central.allOrdersWith (by intros; omega)

public theorem central : Central := by
  exact RatAllWith.centralWith (R := Eq)
    (RatWith.ratAllWith rfl (fun x y => congrArg₂ (· + ·) x y)
      (RatWith.equality upperRat.ratWith lowerRat))

public theorem allOrders : AllOrders := by
  exact central.allOrders

/-- Central weight order formula. -/
public theorem centralOrder : CentralOrder := by
  exact central.headline scalarBasics

/-- Mixed order formula. -/
public theorem mixedOrder : MixedOrder := by
  exact allOrders.headline scalarBasics

/-- Orders of any truncated L-function, at all integers. -/
public theorem order_at_integer
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) {Y : FRep (QpBar p) (AbsGal F)}
    (hg : Y.Geometric) (T : Finset (FinPlace F)) (a : ℤ) :
    (Y.L ι T).ord a = (Y.dual.tate (1 - a)).selmerChi T := by
  exact allOrders.at_int ι hg T a

/-- Geometricity as used to interpret `order_at_integer` etc. -/
public theorem geometric_dual_tate
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {Y : FRep (QpBar p) (AbsGal F)} (hg : Y.Geometric) (n : ℤ) :
    (Y.dual.tate n).Geometric := by
  exact hg.dual.tate n

end OAI.NumberTheory.Langlands.BlochKato
