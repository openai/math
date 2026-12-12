module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Window
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTag
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet

/-!
# The activation bound

This interface plays the role of r:activation, r:consequence and r:budgetB in
the proof of ERH's main theorem.

We bound the cost of adding a family `T` of new sensors. The hypothesis is a
local availability of gains at finite places (weighted by place weights and
the local lowering unit without the thermal factor). The willing places needn't
be the same across a sensor's positive window. Instead of stating an intermediary
derivative bound at every differentiability point as in r:activation, we assume
a robust gain condition and perform both the bend and differentiation internally.
Unlike the general form of r:budgetB we only need to compare to the zero profile.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes

/-- Available gain at each horizontal coordinate in the window of a sensor.

The virtual tag required for any willing place must work on a small horizontal
neighborhood and with some slack. Both the radius and slack are positive and
uniform for the sensor. -/
def Gains {K L : Type} [Field K] [NumberField K]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (z : L → 𝓞 K) (t : Tent)
    (d u goal : ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ δ, 0 < δ ∧
    ∀ s ∈ Set.Icc d u,
    ∃ (D : Finset (FinPlace K)) (n : FinPlace K → ℕ),
      goal ≤ (∑ v ∈ D, v.place.weight * (n v * dLog v.resPrime)) ∧
      ∀ v ∈ D, n v ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n v) (v.toWhole ∘ z)
          (fun g => ∀ P : Plane, P 0 ∈ Set.Icc d u → |Real.log (P 0) - Real.log s| ≤ ρ →
            t.W (P 0) + δ ≤ g P)

/-- Activation bound from uniform surplus over an archimedean height bound `h`. -/
class Law : Prop where
  activation {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
      [Finite L] [Nonempty L] {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h r peak : ℝ} {d u : T.I → ℝ}
      (old : S.Charged V (H.global i) U)
      (hU : 0 ≤ U) (hh : 0 ≤ h) (hr : 0 < r) (hp : 0 < peak)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
      (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)) :
    (r / 2) * ((S ++ T).bar V (H.global i) - S.bar V (H.global i)) ≤
      peak * (U + 4 * Real.exp (-(r / 2)) * ∑ j, 1 / d j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
