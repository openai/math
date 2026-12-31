module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Room
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI

/-!
# Room construction inputs

One packet (tape width `w`, multiplier `m`), cut map `k`; on a pair
of tapes ordered y,x also the **primal** relative rectangle `jet`.
Kernel costs supplied via spectrum.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}
variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Ingredients to build a room. -/
structure Stage (E : Profile G → ℝ≥0∞) (w m : ℝ) (C : R.Bundle) where
  k : Profile G → C.Cut
  jet : Profile G → Profile G → (C.tensor C).Cut
  mw : 0 < m
  pos : 0 < w
  neutral : C.Neutral
  rank : C.rank = m*w
  anti : Antitone k
  paste {a b} : (a ⊔ b : Profile G).mass < w → k (a ⊓ b) = k a ⊔ k b
  continuous : Continuous k
  zero : k 0 = ⊤
  rk_k {a : Profile G} : a.mass < w → rk (k a) = m*(w-a.mass)
  degree {a} : Fits w a → C.d (k a) = ((-(m*charge E w a) : ℝ) : EReal)
  lower {a : Profile G} : a.mass < w → ∀ r : ℝ, ENNReal.ofReal r < E a →
    C.d (k a) < ((-(m*r) : ℝ) : EReal)
  slope {a} : Fits w a → ∀ X, X ≤ k a → C.d X ≤ ((-(a.moment*rk X) : ℝ) : EReal)

  compare {g f} : Fits w g → Fits w f →
    ∀ {a b : Profile G}, Continuous a → Continuous b → a.mass < w → b.mass < w →
      ∀ {δ : ℝ}, 0 < δ →
      (∀ x r, a x < g x → 0 < f r →
        g x - a x + scale r * f r + δ ≤ scale r * b (r * x)) →
      Sb.tensor (k b) (k a) ≤ jet g f
  cross {g g' f f'} : Fits w g → Fits w g' → Fits w f → Fits w f' →
    g' ≤ g → f ≤ f' →
    jet g f ⊔ jet g' f' = jet g' f
  jet_d {g f} : Fits w g → Fits w f →
    (C.tensor C).d (jet g f) =
      ((-(m^2*(f.mass*charge E w g + g.moment*charge E w f)) : ℝ) : EReal)
  jet_rk {g f} : Fits w g → Fits w f → rk (jet g f) = m^2*(w^2-g.mass*f.mass)

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
