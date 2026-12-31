module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Stock
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveMinimize.MinAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI
public import OAI.NumberTheory.Langlands.BaseDescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.GenericPad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalPad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState
import OAI.NumberTheory.Langlands.LMS.Sections.Convex

/-! # Assemble firing stock -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem stock_of_inputs [HaveGroupingKit] [HaveSolarGrouping] [QevalAPI]
    [EvalExtreme] [LMS.DichotomyAPI.{0}] [HaveTiltTrick] [HaveMinimize]
    [BaseDescentAPI] [DescentAPI]
    (c : LMS.ConvolutionAPI.{0}) [HaveSun] (B : Base) [B.Valid] :
    Ambient B.R ∧ Stock B.R := by
  obtain ⟨κ,hκ⟩ := B.exists_ec
  have d := B.descentScope
  have := DescentAPI.scales d
  have ha : Ambient B.R := inferInstance
  exact ⟨ha,{
    toGroupingKit := inferInstance
    toSolarGrouping := HaveSolarGrouping.groups B.R
    paste := QevalAPI.paste hκ
      ⟨fun n => B.prime (Infinite.natEmbedding _ n),
        fun _ _ h => B.coprime_prime (fun e => h ((Infinite.natEmbedding _).injective e))⟩
    segment hx hy t := ⟨hx.interp hy t,hx.rep_interp hy t⟩
    generic := (c _).mpr inferInstance
    eval e := (c _).mpr e.pure
    evalPure e := e.pure
    theory f h := (HaveMinimize.strong ha f h).toTheory
    padGen A H := generic_pad A H (DescentAPI.cuts d)
    padLoc v := v.system_pad (DescentAPI.forms d)
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
