module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.SpotAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Venue.Convergence
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Bare
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Local

/-!
# Supply APIs modulo P1 (and high-query argument for the main API)
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter _root_.Topology
open scoped Ac


lemma supplySpot [KernelAPI] [ChargeTensorAPI] [FocusSlopeAPI] [OptimizationAPI] :
    SpotAPI where
  spot x hx _ hU _ hc _ he := spot_aux x.M.good.optimizerLaws x hx hU hc he

lemma supplyGeo [KernelAPI] [ChargeTensorAPI] [FocusSlopeAPI] [OptimizationAPI] [HighAPI] :
    GeoAPI where
  geo _ _ _ _ := {
    scene := Scene.nonempty
    rank B := B.rank_scene
    zero B := B.rank_zero
    volume_bare := volume_bare
    convergence hn B M k P _ _ N w Q hw hQ :=
      B.convergence hn (comparison M.good.optimizerLaws M) k P N w Q hw hQ
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
