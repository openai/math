module

public import OAI.NumberTheory.Beal.SectorTap
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone NumberField Real

/-- A residual length certificate. -/
structure Residual {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
    (B : Matrix A A (𝓞 K)) (h w : A → ℝ) (len : (K →+* ℂ) → A → ℝ) where
  /-- Specifies the earlier rows. -/
  rank : A → ℕ
  /-- Lower-triangular operations furnishing small residuals. -/
  lo : (K →+* ℂ) → Matrix A A ℂ
  diag : ∀ σ a, lo σ a a = 1
  tri : ∀ σ a b, lo σ a b ≠ 0 → a = b ∨ rank b < rank a ∧ h a ≤ h b
  nonneg : ∀ σ a, 0 ≤ len σ a
  norm_sq : ∀ σ a,
    ∑ b, ‖(lo σ * B.map (fun x => σ x)) a b‖ ^ 2 * exp (2 * w b) ≤ exp (2 * len σ a)

/-- Sweep entropy bound with slack parameter `d` (sufficiently large depending
only on the number field). `w` are input log-widths, `len` are residual
log-length bounds for extracting rows at each embedding after seeing earlier
rows.

The cost bound has the main term predicted by residual lengths,
plus `d^2` per row per unit of raising and an exponentially small fee. -/
def SweepEntropy (K : Type) [Field K] [NumberField K] (d : ℝ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] (L : Series u)
    {A : Type} [Fintype A] {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ},
    Residual B h w len →
    ∀ {c : Cut} {t H R : ℝ}, c.I.hi - c.I.lo ≤ 2 → 0 ≤ t → t ≤ H →
    (∀ a, h a ∈ Set.Icc t H) → d ≤ R → (∀ a, w a ∈ Set.Icc 0 R) →
    ∀ {X : Type} [Finite X] [Nonempty X] {E : Env X} (f : A → X → 𝓞 K),
    (∀ a, E.Typed c.I (f a)) →
    (∀ (σ : K →+* ℂ) a x, ‖σ (f a x)‖ ≤ exp (w a + d)) →
    (Finset.univ.sup (fun a => Read.tapMod c (h a) 0 (fun x => ∑ b, B a b * f b x)) :
      Read L (fun _ => E)).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 (f a))
      (Asymptotic.const u (c.J.mass * (∑ a, (h a - t) * ((∑ σ, len σ a) + d^2))
        + Fintype.card A * (d * H * R * exp (-d/4))))

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
