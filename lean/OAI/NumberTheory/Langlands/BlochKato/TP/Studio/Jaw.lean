module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed

/-!
## Jaws: tiny tests near any center
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- An anchor probing immediately near `z`. -/
structure Nip (U : Set (TimeGroup K)) (h : ℝ) (z : TimeGroup K) (X : Anchor K) : Prop where
  nn : 0 ≤ X
  le (x) : X x ≤ h
  near (x) : 0 < X x → x * z⁻¹ ∈ U

variable (K) in
structure JawAPI : Prop where
  jaw (p : Seam K) (hp : 0 ≤ p) (ε : ℝ) (he : 0 < ε) :
    ∃ U ∈ nhds (1 : TimeGroup K), ∃ h : ℝ, 0 < h ∧ ∃ d : ℝ,
      ∀ z : TimeGroup K, ∃ Y : Anchor K, 0 ≤ Y ∧
        Anchor.width Y = max (p.flip.mass - ε) 0 ∧
        (∀ y, Y y ≤ p.flip (y * z⁻¹)) ∧
        (∀ y, 0 < Y y → z.1.toAdd - d < y.1.toAdd) ∧
        ∀ X, Nip U h z X → p.Grip (Pole.anchor X) (Pole.anchor Y)
  probes {U} : U ∈ nhds (1 : TimeGroup K) → ∀ {h w : ℝ}, 0 < h → 0 ≤ w → ∀ d : ℝ,
    ∃ (n : ℕ) (X : Fin n → Anchor K), (∑ i, Anchor.width (X i)) = w ∧
      (Pairwise fun i j => X i ⊓ X j = 0) ∧
      ∀ i, 0 < Anchor.width (X i) ∧
        (∀ x, 0 < X i x → d < x.1.toAdd) ∧
        ∃ z, Nip U h z (X i) ∧ d < z.1.toAdd

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
