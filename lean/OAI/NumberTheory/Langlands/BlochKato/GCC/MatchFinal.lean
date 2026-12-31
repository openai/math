module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Actuation
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Supply
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
import OAI.NumberTheory.Langlands.BlochKato.GCC.Match
import OAI.NumberTheory.Langlands.BlochKato.GCC.PaintSupply

/-! # GCC input: Supply and Actuation from the P8 spine -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

theorem supplyAndActuation
    [PeriodRings] [LocalWDData] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine] [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.ReciprocitySpine] [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone]
    {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) :
    Supply T.K ι ∧ Actuation T.K ι :=
  ⟨supply T.K ι, actuation T.K ι⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC
