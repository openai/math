module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Pin

/-!
# Cyclotomic period law

For a fixed tower, frame and pin, `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.PeriodLaw`
specifies the normalization of the classes on the elliptic curve
by their dual exponential.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)

variable {W : WeierstrassCurve ℤ} {p : Primes} {P : Places}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Cyclotomic-field element (as list of conjugates d(a)=a(d(1))),
prescribed by its Fourier coefficients. -/
structure Ratio (F : Frame W p P ι) (v : ι → ℤ) (n : ℕ) (d : Deck p n → Qbar) : Prop where
  covariance (g : Γ) (a) : g (d a) = d (reduce p n (κ p g) * a)
  fourier (χ : Deck p n →* ℂ) (e : ℤ) : χ (-1) = e →
    F.period (F.y e) * (∑ a, χ a * P.ιInf (d a)) = F.pair (F.y e) v * F.L n χ

/-- Algebraicity for all Betti inputs v and levels n. -/
def Ratios (F : Frame W p P ι) : Prop :=
  ∀ v n, ∃ d, Ratio F v n d

/-- Specialize a tower cocycle z to level n in the label variable (includes
untwisting), take coefficient at a, and restrict to a decomposition group.
Only used over ℚp(ζ_{p^n}), where still a cocycle. -/
def label (P : Places) (T : Tower p) (z : Γ → ι → T.Ω) (n : ℕ) (a : Deck p n)
    (g : Galois ℚ_[p]) (i : ι) : ℚ_[p] :=
  (T.evalLabel n (z (P.loc p g) i)).coeff a

/-- Period law on input v. The numerator cocycle z and denominator b are
intended to represent z/b (assume b nonzero). Use ζ the system of roots
corresponding to positive 2πi, as in the frame.
-/
def PeriodLaw (F : Frame W p P ι) {ζ : ℕ → Closure p}
    (pin : Pin P (κ p) F.ρ F.J ζ F.v F.s)
    (T : Tower p) (v : ι → ℤ) (b : ℤ_[p]) (z : Γ → ι → T.Ω) : Prop :=
  ∀ n, ∃ d, Ratio F v n d ∧
    pin.Read n (label P T z n 1)
      (algebraMap ℚ_[p] _ b * P.ι p (d 1))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
