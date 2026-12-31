module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ConcreteClosure
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChart
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.SpreadProper
public import OAI.NumberTheory.Langlands.AG.ChowLemma
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProperConstructible.Arch
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBasis
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Universal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ribbon
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.GeoAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Comparison
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Concert
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Garden
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GrassyClosure
import OAI.NumberTheory.Langlands.AG.BasicClosure
import OAI.NumberTheory.Langlands.AG.CartierProof
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChartClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure
import OAI.NumberTheory.Langlands.AG.GeometrySpreadClosure
import OAI.NumberTheory.Langlands.AG.ChowClosure
import OAI.NumberTheory.Langlands.AG.LynFactsClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.MarkerProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PicDescentClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.EarlyClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ResidueProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProperTheorem
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.EClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.DiagonalClosure

/-!
# Common étale spine

Assembly only.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine

open NumberTheory.Langlands

open AG

set_option autoImplicit false

/-! ## Background geometry -/

theorem cartierAPI : CartierAPI := by
  exact AG.cartierAPI

theorem grassAPI : Grass.API := by
  exact Grass.api

theorem testChartAPI : TestChartAPI := by
  exact EtaleTheory.testChartAPI

theorem affineSpreadLaw : AffineSpreadLaw := by
  exact AG.affineSpreadLaw

theorem spreadProper : SpreadProper := by
  exact AG.spreadProper

theorem chowLemma : ChowLemma := by
  exact AG.chowLemma

theorem lynFacts : LynFacts := by
  exact AG.lynFacts

/-! ## Diagonal, de Rham -/

section
attribute [local instance] Spine.cartierAPI grassAPI Spine.testChartAPI

theorem geoAPI (K : Type) [Field K] [IsAlgClosed K] : HTheory.GeoAPI K := by
  exact HTheory.geoAPI K

theorem comparisonAPI : HTheory.ComparisonAPI := by
  exact HTheory.comparisonAPI

theorem lefschetzAPI : HTheory.LefschetzAPI := by
  exact HTheory.lefschetzAPI

theorem concert : DR.Concert := by
  exact DR.concert grassyAPI (fun K _ _ => (geoAPI K).diagonalCenter)

theorem garden : DR.Garden := by
  exact DR.garden grassyAPI

end

/-! ## Proper base change, finiteness & constructibility -/

attribute [local instance]
  Spine.chowLemma Spine.lynFacts Spine.affineSpreadLaw
  concrete picDescent curveAPI markerAPI

attribute [local instance] AG.finiteNormalizationAPI AG.fieldNormalizationAPI

theorem coverCompactAPI : CoverCompactAPI := by
  exact EtaleTheory.coverCompactAPI

theorem properBC : ProperBC := by
  exact baseChange

theorem carouselTheory : CarouselTheory := by
  exact carouselClosed

attribute [local instance]
  Spine.coverCompactAPI Spine.properBC Spine.carouselTheory
  residueKunneth curveBeam

theorem lynBasis : LynBasis := by
  exact EtaleTheory.lynBasis

theorem universalCycle : UniversalCycle := by
  exact EtaleTheory.universalCycle

theorem ribbonTheorem : RibbonTheorem := by
  exact EtaleTheory.ribbonTheorem

theorem lynBeam : LynBeam := by
  exact EtaleTheory.lynBeam

attribute [local instance] Spine.lynBasis Spine.lynBeam

theorem properConstructible : ProperConstructible := by
  exact EtaleTheory.properConstructible

attribute [local instance] Spine.properConstructible

theorem properAdic : ProperAdic := by
  exact EtaleTheory.properAdic

attribute [local instance] Spine.properAdic

theorem wheelLaws [Concrete] : RAdic.WheelLaws := by
  exact RAdic.wheelLaws

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine
