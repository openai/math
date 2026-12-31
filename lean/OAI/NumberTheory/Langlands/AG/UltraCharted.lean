module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.UFrame.SpaceUltra
public import OAI.NumberTheory.Langlands.VClosed.VClosed

/-!
# Ultrapower representation on charted spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Filter

/-- Tools for charted spaces over a field. -/
class UltraCharted (k : Type) [Field k] : Prop where
  repExact {X : Space k} : Charted X → ∀ {I : Type} (Δ : UFrame I)
    {A : CommAlgCat.{0} k}, VClosed A → Δ.RepExact A X
  etale_chart {X : Space k} : Charted X → ∀ p : X.Pt,
    ∃ (A : _) (x : X A), Etale (ofPoint x) ∧ p ∈ Set.range (point x)

alias Charted.repExact := UltraCharted.repExact
alias Charted.etale_chart := UltraCharted.etale_chart

end OAI.NumberTheory.Langlands.AG
