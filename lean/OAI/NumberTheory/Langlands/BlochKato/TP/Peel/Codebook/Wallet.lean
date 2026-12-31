module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Postage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-!
# Uniform seam wallet

The geometric input to bit coding on finite assays.
Part of TP AV.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook

open Real Light Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} (X : TimeGroup K → Matrix J J ℝ)

/-- Properties of the profile P on which we'll get a comb. -/
structure Wallet (h m B C W : ℝ) (P : Profile K) : Prop where
  moment : P.moment ∈ Set.Ioo m B
  small (i j x) : 0 < P x → √h * |X x i j| ≤ 1/16
  /-- Coupon for any split with a movement gap. -/
  coupon (i j) {u : ℝ} (hu : 1 ≤ u) {F G : Profile K} :
    Gentle F → Gentle G → F ≤ P → G ≤ P →
    (∀ x y, 0 < F x → 0 < G y → 1 ≤ exp (C*u) * √h * |X x i j - X y i j|) →
    Coupon F G (W * h * u)
  cover {s k : ℝ} : 1 ≤ s → B * s ≤ k → Covered P (ink K (h * s)) (ink K k)

/-- Can have moment above any m paying cutoff ratio B > m.
W (coupon fee coefficient) is uniform in depth h. -/
def Supply : Prop :=
  ∀ {m B C : ℝ}, 0 < B → m < B → 0 < C → ∃ W : ℝ, 0 ≤ W ∧
    ∀ h : ℝ, 1 ≤ h → ∃ e : Seam K,
      (∃ c t, e.Sash (c-0.06) (c+0.06) t) ∧
      ∀ {P : Profile K}, Gentle P → (∀ z, P z = e z) → Wallet X h m B C W P

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook
