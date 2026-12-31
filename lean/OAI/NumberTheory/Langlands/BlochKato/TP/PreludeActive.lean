module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Bright
public import OAI.NumberTheory.Langlands.BlochKato.TP.Hit
public import OAI.NumberTheory.Langlands.NormalizationAPI

/-! Analytic input to TP. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter TimeGroup Wind

variable [PeriodRings] [LocalWDData]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    (H : HilbRep (TimeGroup K))

/-- For each simple central-weight coefficient,
detect its matrix action (in arithmetic normalization). -/
def Active : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ))
    (D : Type) [Fintype D] [DecidableEq D],
    V.Geometric → V.Simple → V.HasWeight ι (-1) → V.dim = Fintype.card D →
    ∃ (U : K → Matrix D D ℂ),
      Bright H U (V.ordL ι ∅).toNat ∧
      (∀ᶠ (q : Nat.Primes) in cofinite,
        ∀ y : PlacePt K, y.rational = (place q).toPlace →
        ∀ z ∈ y.D, ∀ j : ℕ, scale z = (q.val : ℝ) ^ j →
          (Real.sqrt (scale z) : ℂ) * (U z.2).trace = ι (V.char ((place q).aFrob ^ j))) ∧
      ∃ r : ℕ, ∀ᶠ (q : Nat.Primes) in cofinite, ∀ j : ℕ,
        IsIntegral ℤ ((q.val : QpBar p)^(r*j) * V.char ((place q).aFrob ^ j))

end OAI.NumberTheory.Langlands.BlochKato.TP
