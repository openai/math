module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Inputs
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Curve
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
import OAI.NumberTheory.Langlands.BlochKato.GCC.InputProof

/-! # GCC: reciprocity in one position from the P6 and P8 spines -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable [PeriodRings] [LocalWDData] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.ReciprocitySpine] [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone]
  {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
  {p : ℕ} [Fact p.Prime]

theorem curveSystem (ι : QpBar p ≃+* ℂ) : CurveSystem T.K ι :=
  curveSystem_of T.K ι

theorem inputsLocal {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
    {ι : QpBar p ≃+* ℂ}
    (ze : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F), _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ze T.K e)
    {A : Label p G} {c : Cover T.K G}
    (cor : Corresponds ι A c) (full : Full A) :
    InputsLocal ι A :=
  Cover.inputsLocal_of ze cor full

end OAI.NumberTheory.Langlands.BlochKato.GCC
