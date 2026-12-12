module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalEstimates
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Locus
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnPoints
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ComparisonSample
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Tangent
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ExactSample
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.WindowReturns
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.UnitWindow
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LargeWindow

/-! Closing the main ReturnEstimates bridges. -/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

theorem bridges : Bridges where
  captures := captures
  projection := projection
  records := records
  inclusion := inclusion
  twins := twins
  transport := transport
  tangent := tangent
  sample := sample
  small_point := small_point
  packets := by
    eventually M =>
    have h := ‡unitWindow
    have g := ‡largeWindow
    intro i
    exact ‡voyage @h @g

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
