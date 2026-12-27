module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Spec

/-! # Terminal landing principle

Given a vertical series at positive scale D.z and the Slot degree bounds,
it lands at some RAM cubby slot with the required numerical and
independence estimates.

To evaluate a lane, push it along the dyadic radix to the slot width,
then project to the cubby quotient. The tape wall identity gives the
rank of the image, and the digit rule controls its depth. See
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.eventually_landing`. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.FullSha.Terminal

variable {A : Arith.{u}}

variable [Shifts A] {k : Knob}

def Landing (K₀ : Level) (T : Tape A) (s : Stage k) : Prop :=
  ∀ (K : Level) (h : K₀ ≤ K) (p : Nat.Primes),
    K.Unram p → s.P ≤ Real.log p.val → Real.log p.val ≤ 2 * s.P →
    ∀ (V : A.C) [Neutral V], mass V = 1 →
    ∀ Q : Pins K p → SimpleScore (Cut V),
      s.InkOK Q → (∀ v, (Q v).Clear) →
      ∀ D : Series T V,
        Vertical Q s.qWidth (s.P ^ (-20:ℝ)) (s.P ^ (-5:ℝ)) D →
        (∀ c : Cubby s h, c.Under Q T) →
        ∃ (c : Cubby s h), ∃ t r err dest,
          D.Landed (s.P ^ (-5:ℝ)) t r err (c.slot Q T).arrow dest ∧
          (∀ u, c.Regular Q T (dest (D.L u))) ∧
          err + 2*s.P ^ (-5:ℝ)*D.z*s.θ/c.μ ≤ s.P ^ (0.56:ℝ)

end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
