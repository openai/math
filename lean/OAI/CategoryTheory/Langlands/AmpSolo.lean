module

public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.Stock.Basic

/-!
# Stock by amplification

Requested by pins for composing the two successive amplifications.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

class AmpSolo : Prop where
  /-- Full amplification, without control properties required. -/
  full {C : Ac.{0}} [Tensor C] {S : Store.{0}} {B : ChartBook S}
      (P : WireSys C) (K : PackOn B C) (s : K.Small P.mass) :
    ∃ (T : WireSys C) (A : P.Amplifier K T), A.Full
  /-- Full amplification to a stock. -/
  stock {C : Ac.{0}} [Tensor C] [QLinear C] {S : Store.{0}} {B : ChartBook S}
      (P : WireSys C) [P.Independent] [P.HasTransverse]
      (K : PackOn B C) (s : K.Small P.mass) (c : K.Cofinal P.mass) :
    ∃ (W : Stock C S) (A : P.Amplifier K W.sys),
      W.Sound ∧ A.Full ∧ A.Dances (.id S) W.ctrl.storage

end OAI.CategoryTheory.Langlands
