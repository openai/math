module

public import OAI.NumberTheory.Langlands.AG.Birational
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-!
# Normalization and perfection: interface
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable (k : Type) [Field k]

class ChartedNormalizationAPI : Prop where
  perfection {X : Space k} [IsScheme X] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hn : NormalP X) : NormalP (X.perfection p)
  model {X : Space k} (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hx : PerfectQP X) (hn : NormalP X) :
    ∃ Y : Space k, QP Y ∧ NormalP Y ∧ Nonempty (X ≅ Y.perfection p)
  prod {X Y : Space k} (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hn : NormalP X) (hx : Charted X) (hy : Smooth (toPt Y)) : NormalP (X ×ₛ Y.perfection p)
  normalization {X : Space k} (hx : Charted X) :
    ∃ (Y : Space k) (f : Y ⟶ X), Charted Y ∧ PQPProper f ∧ IsNormalization f

alias NormalP.perfection := ChartedNormalizationAPI.perfection
alias PerfectQP.exists_model_normal := ChartedNormalizationAPI.model
alias NormalP.prod_smooth := ChartedNormalizationAPI.prod
alias Charted.normalization := ChartedNormalizationAPI.normalization

variable {k}

lemma Charted.normal_dense [ChartedNormalizationAPI k] {X : Space k} (hx : Charted X) :
    ∃ s : Set X.Pt, IsOpen s ∧ Dense s ∧ NormalP (X.onSet s).space := by
  obtain ⟨_, _, -, -, h⟩ := hx.normalization
  exact h.normal_dense

end OAI.NumberTheory.Langlands.AG
