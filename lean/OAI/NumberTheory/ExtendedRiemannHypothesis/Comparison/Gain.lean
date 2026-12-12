module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.TagTest
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost

/-!
# Finite comparison interface

* `Admissible`: as r:admissible with parameters explicit at a single
  scale; see also variations noted in the low and test definitions.
* `gain`: normalized excess price (r:normalized).
* `UnboundedGain`: quantified existence of the geometric construction
  with arbitrarily large gain.
* `GainLowerBound` supplies the lower bound used to deduce the critical line.

These configurations are of twofold interest. On the construction
side of the comparison we want `UnboundedGain` when the digit prime
is sufficiently large. On the arithmetic side we want an eventual
upper bound on `gain` (at fixed size parameter) under the prime
excess assumption. We will use the **same** fixed pair of prices
on both sides.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {E ι : Type} {n : ℕ}

/-- Final output site. -/
def finalSite : Plane := (1 / 100 : ℝ) • axis

/-- `T⁺` as a view. Add low residues, then outputs (combined as a tuple at
the final site). As always we use this as a centered label tensor. -/
def View.withFinal (V : View Plane E) [Finite ι] (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) : View Plane E :=
  V.withLows lows ⊔ View.copy finalSite (fun e i => y i e)

/-- Admissibility for low signals indexed by `ι`, outputs in `n` lanes,
centered label view `V` on `E`. We always use finite nonempty `E`,
positive `n`, though not needed as parameters in the definition itself.
`C` is a size parameter, uniform across scales in final uses.

Following the paper:
* `b` takes the role of `m^ξ`.
* We specify a uniform error allowance of the form
  constant times `sqrt(log m)` in the output height. -/
structure Admissible (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ)
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 50) ((s.m : ℝ) ^ C)
  height (j : Fin n) (e : E) :
    WidthLE (y j e) (s.m * Q.c + C * Real.sqrt (Real.log s.m))
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (j : Fin n) (P : Momentum) (hP : P.s = 1) : A.Pass s.m (t.eval (y j)) P

/-- Excess price per lane, to be compared between two bounds. -/
def gain [Finite E] (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : ℝ :=
  (J.center (V.withFinal lows y) - H.center V - charge lows) / n

/-- Constructing an admissible example with growing gain per lane. -/
def UnboundedGain (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
      (ι : Type) (_ : Fintype ι) (n : ℕ) (_ : NeZero n)
      (V : View Plane E) (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V lows y ∧ R ≤ gain H J V lows y

/-- Target theorem on the constructive side. Relative to r:construction:

* Arbitrary number field; arbitrary pair of cold plane prices suffice here.
* Adjusted scales, low requirements and test (see definitions).
* We state arbitrarily large gain rather than an explicit growth rate. -/
def GainLowerBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
    1000000 ≤ Q.q → ∀ sa H J, UnboundedGain Q sa H J

end OAI.NumberTheory.ExtendedRiemannHypothesis
