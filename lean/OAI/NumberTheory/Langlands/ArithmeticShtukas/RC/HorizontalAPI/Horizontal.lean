module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.TFun.Coeff

/-! # Horizontal comparison target

Law comparison on the *completed* unary horizontal system. The
`WireSys.Model` uses all subquotients. HC in action form as used in
Paper 4. Also includes externality.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve

class HorizontalAPI : Prop where
  hc {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
      (m : T.unary.Model) :
    m.wire.HC
  external {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
      (m : T.unary.Model) :
    m.wire.External
  scales {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
      (m : T.unary.Model) :
    m.wire.Scales 1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
