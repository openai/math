module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
public import OAI.NumberTheory.Langlands.BlochKato.GCC.GalleryComparison
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Inputs
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Curve
public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
public import OAI.NumberTheory.Langlands.LAG.CompactAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GeomAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Result
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.CompletedFunctions
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.BlochKato.GCC.Paired.Closure
import OAI.NumberTheory.Langlands.BlochKato.GCC.TateClosure
import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltClosure
import OAI.NumberTheory.Langlands.BlochKato.GCC.MatchFinal
import OAI.NumberTheory.Langlands.BlochKato.GCC.Normalize
import OAI.NumberTheory.Langlands.BlochKato.GCC.RenderPlay
import OAI.NumberTheory.Langlands.BlochKato.GCC.CarryLift
import OAI.NumberTheory.Langlands.BlochKato.GCC.InputsFinal
import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongTheorem
import OAI.NumberTheory.Langlands.LAG.CompactClosure

/-!
# Compact comparison

Paper 9 gc:compact-comparison, gc:inputs:local.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open FundamentalCurve GlobalLanglandsGroup

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance] spine
attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.reciprocitySpine _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.backbone HaveComponent.proved LAG.compactAPI

variable {p : ℕ} [Fact p.Prime]

private theorem focus
    (ι : QpBar p ≃+* ℂ) : Focus ι := by
  intro G L _ _ _ _ _ _ _ _ _ _ D d r h
  have : ConnectedSpace (spire G).ker := roof_connected G
  have : ConnectedSpace (spire L).ker := roof_connected L
  apply h.aligned
  have a := D.play d
  have many := manyTilt a.toAccurate a.full (D.tabProjective d (arithProjective ι))
  apply many.mono
  rintro U ⟨o,i,t⟩
  exact ⟨o,i,tate_open U o,t⟩

public theorem dictionaryAPI : GeoAPI ∧ IndGeomAPI ∧ LAG.CompactAPI := by
  exact ⟨inferInstance,inferInstance,inferInstance⟩

public theorem comparison {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (ι : QpBar p ≃+* ℂ) :
    CurveSystem T.K ι ∧
    CompactComparison T.K ι ∧
    Actuation T.K ι ∧
    ∀ (W : Type) [Group W] [TopologicalSpace W] [GalCompact W] [ComponentArtin W]
      (A : Label p W) (c : Cover T.K W),
      Full A → Corresponds ι A c →
        InputsLocal ι A ∧ Prolonged ι A c := by
  obtain ⟨s,a⟩ := supplyAndActuation T ι
  refine ⟨curveSystem T ι, normalize (focus ι) s, a, ?_⟩
  intro W _ _ _ _ A c full cor
  exact ⟨inputsLocal T (Closure.ze T) cor full, prolonged cor full a⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC
