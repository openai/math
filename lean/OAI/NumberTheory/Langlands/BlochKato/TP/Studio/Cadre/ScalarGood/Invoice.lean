module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.BoxCut

/-! # Scalar assumption for visibility -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace Studio.Cadre

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (D : Cadre K)

/-- Rise preserves **and reflects** the smallness predicate;
there is an estimate for cutting. -/
structure ScalarGood
    (sm : ∀ d (m : ℕ) [NeZero m], ℝ → Set (D.X (Coef.of (ZMod m)) d)) : Prop where
  rise : ∀ {d v}, BoxHigh D.b d → d ≤ v →
    ∀ (m : ℕ) [NeZero m] {r : ℝ}, 1 ≤ r → ∀ x,
    D.boxRise _ d v x ∈ sm v m r ↔ x ∈ sm d m r
  cut : ∃ c : ℝ, 1 ≤ c ∧ ∀ {i a p v d w}, BoxSplit D.b i a p v d w →
    ∀ (m : ℕ) [NeZero m] {r H : ℝ}, 1 ≤ r → 2 ≤ H → ∀ {x}, x ∈ sm v m r →
      D.E.Force (c * boxVol D.b d / H) (fun g =>
        g • D.boxCut _ v d w x ∈ sm d m (H^c*r))

end Studio.Cadre
end OAI.NumberTheory.Langlands.BlochKato.TP
