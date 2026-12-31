module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FieldBook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AuthenticPolicy.FullPolicy
public import OAI.NumberTheory.Langlands.PicardLoc
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants

/-! # Motion laws for a world -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [HaveStabilizers]
namespace Athena
variable (W : Athena g)
variable [W.B.Valid] [W.T.Valid]

/-- In particular, our chosen Picard map satisfies the finite image law. -/
class Credible : Prop where
  reaches : ∃ n, g.split = W.P.K n
  authentic : AuthenticPolicy g W.T.K
  winning : WinningPolicy W.T.K
  second : SecondCountableTopology W.T.K
  secant : W.T.SecantLaws
  loc : PicardLoc W.T.K
  picard : PicardLaws W.T.K
  finite : PicardFinite W.T.K
  absorption : Absorption W.T.K
  donor : DonorLaws W.T.K
  scope : ScopeAPI W.T
  placement : PlacementAPI W.T
  hushing : Hushing W.T

attribute [instance] Credible.second Credible.secant Credible.picard Credible.finite
  Credible.loc Credible.authentic Credible.winning
  Credible.absorption Credible.donor Credible.scope Credible.placement Credible.hushing

end Athena
end OAI.NumberTheory.Langlands.ArithmeticShtukas
