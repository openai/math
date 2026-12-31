module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalTower
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.FundamentalCurve.PicardHave

/-!
# Local-parameter spine (contact-free interface)
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve

open GlobalLanglandsGroup

/-- The local-parameter results independent in their *statements* of contact,
including prerequisites on Picard maps, Weil maps, stabilizers, etc. -/
class EnoughParam : Prop where
  [havePrime : HavePrimeDistribution]
  [haveWeil : HaveWeilMap]
  [haveSC : HaveSC]
  fullLocalLaws {B : Base} [B.Valid] (T : Tower B) [T.Valid] : FullLocalLaws T.K
  fullLocalPicard {B : Base} [B.Valid] (T : Tower B) [T.Valid] : FullLocalPicard T.K

attribute [instance] EnoughParam.havePrime EnoughParam.haveWeil EnoughParam.haveSC
  EnoughParam.fullLocalLaws EnoughParam.fullLocalPicard

end OAI.NumberTheory.Langlands.FundamentalCurve
