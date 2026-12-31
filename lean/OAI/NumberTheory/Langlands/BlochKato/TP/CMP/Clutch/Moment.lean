module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.StarRay

/-! # Target peak length bound on slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


variable {E : Point}

/-- Uniform cost (m_k) and tunable thinness predicate (p) for pressure. -/
def Moment (F : Fabric E.R (Paint K)) (b m : ℕ → ℝ) (p : Win → ℝ → Prop) :=
  ∀ (d : Holes) (k : ℕ), 1 ≤ k →
    ∀ w : Win, w.mass = 1 → ∀ a : ℝ, 0 < a → a ≤ 1 → p w a →
      ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ < a →
        ∀ D : Fan, D.leaves.card = k → (∀ i ∈ D.leaves, D.win i = w) →
          b D.root ≤ 1 → (∀ i ∈ D.leaves, b i = 1-γ) →
            E.length (((migrate K D D.leaves).sx F d).H k) ≤
              ENNReal.ofReal ((C * γ^k + m k * a^2 * γ^(k-1)) /
                (b D.root * (1-γ)^k))

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
