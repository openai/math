module

public import OAI.ArithmeticGeometry.Langlands.LAND.Supply
import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Ready
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure
import OAI.NumberTheory.Langlands.Tensor.InnerProductClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.WireClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.ExistClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ClosureRawPG
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.LoanClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.KitClosure
import OAI.NumberTheory.Langlands.Charts.Volume.SharpClosure
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.RepeatClosure

/-! Closure: certificate supply. -/

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands ArithmeticIntersections

public theorem certSupply [LMS.CompletionTheory.{0}] : CertSupply := by
  have := Sep.loanAPI
  exact @Drum.supply _ Tensor.placementAPI Tensor.scoreAPI Sep.volXAPI Sep.wireAPI
    Sep.rawXPG Sep.Coupon.voucherAPI repDescent _ Sep.forkKit
    Charts.Volume.sharpAPI LMS.convolutionAPI (Tensor.innerProductAdelic _)
    (fun c => Sep.LoanAPI.gain c)

end OAI.ArithmeticGeometry.Langlands.LAND
