module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Record
public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Seam
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.HighProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Reading
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Supply
import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Assembly
import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometry.GeometryClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ

open ArithmeticIntersections Arith Cen TimeGroup

attribute [local instance]
  ChargeTensorAPI.proved
  FocusSlopeAPI.proved
  HaveTapeSource.proved
  HaveTapeTransfer.proved
  HaveTiltTrick.proved
  KernelAPI.proved
  modesTheory
  OptimizationAPI.proved
  VolumeGeometry.proved

public theorem ambient (B : Base) [B.Valid] : B.R.Ambient := by
  infer_instance

public theorem geoAPI : GeoAPI := by
  have := supplySpot
  have := highProof
  exact supplyGeo

variable {R : Arith} [R.Ambient] {P : PrimePlaces R} {G : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

public theorem reading (s : Sample P G) : Reading s := by
  exact record_proof

public theorem centered {m : PrimeMotion P G} (hm : m.IsLevel) : Theorem m := by
  have := geoAPI
  exact result hm

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
