module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalAPI.Horizontal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalCornerAPI.HorizontalCorner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.FiniteLaw

import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalCornerProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.DockProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.Logic.Langlands.Deliver
import OAI.NumberTheory.Langlands.Law.AttainClosure
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Law.InkAPI.InkClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalSquareAPI.SquareClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.DisjClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI.RichClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerAPI.PowerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI.ProvisionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompassAPI.CompassClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NarrowAPI.NarrowClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ThawAPI.ThawClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.GeometryAPI.GeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LargeBatteryAPI.LargeClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure

/-!
RC conclusions, final input selection.
Proof reductions in `Upper`, `Run`, `Blow`, `Wind`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections Arith FundamentalCurve Law Transverse

attribute [local instance]
  HasWireExtensions.proved HasWireRealizations.proved
  BaseStrongAPI.proved LargeBatteryAPI.proved
  LimitsAPI.proved DiagonalAPI.proved
  GeometryAPI.proved
  PowerAPI.proved ProvisionAPI.proved CompassAPI.proved ThawAPI.proved Map.specAPI

private theorem legAPI
    : LegAPI := by
  have := InkAPI.proved
  have := RichAPI.proved
  have := DiagonalSquareAPI.proved
  have := NarrowAPI.proved
  have := wind
  exact leg

public theorem HorizontalAPI.proved : HorizontalAPI := by
  have := legAPI
  exact horizontal

public theorem FiniteLawAPI.proved : FiniteLawAPI := by
  have := TowerCompletionAPI.proved
  have := ProductLawsAPI.proved
  have := HaveTiltTrick.proved
  have := ChargeTensorAPI.proved
  have := legAPI
  have := HorizontalAPI.proved
  have := dock
  have := relative
  exact finiteLaw

public theorem HorizontalCornerAPI.proved : HorizontalCornerAPI := by
  have := InkAPI.proved
  have := RichAPI.proved
  have := NarrowAPI.proved
  have := wind
  exact horizontalCorner

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
