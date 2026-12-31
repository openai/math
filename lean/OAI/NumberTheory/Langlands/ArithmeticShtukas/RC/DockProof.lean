module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Upper
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing
public import OAI.NumberTheory.Langlands.BaseAmbient

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve Arith

theorem dock [TowerCompletionAPI] [HaveTiltTrick] [ChargeTensorAPI] : DockAPI where
  price B _ _ := pricing B.R
  degree T := ⟨T.complete.scales,T.complete.dense⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
