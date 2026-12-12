module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sample
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs

/-!
# Sensor laws: statement

This file packages consequences of the mask estimates and product formula,
including the contribution of the archimedean places. We streamline the
argument of "Activation" (r:sectorbounds, r:arch, r:activation): the product
formula will be applied to pressure comparisons **with intercept penalties**
instead of charging sectors via explicit activation rates. The basic
intercepts to penalize on each sensor are:

* A common shift of all intercepts, by a cost of `h+R`, where `h` bounds
  log width at infinity, `R≥0` a tunable radius;
* A cost `exp(-R)` on just the head taps (on input minus row);
* Arbitrarily small cost on side taps.

The latter two are affordable via envelope and a valid cut `d` and account
for the term `4 exp(-R)/d` below. For the *new* sensors, we keep the common
shift in the comparison statement, as their `h+R` will ultimately be
canceled with tag gain. For the *old* sensors, the `Charged` predicate will
let us work at the original intercepts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real

/-- `U` accounts for archimedean overhead on `S`. The first-order
shift cost bound holds even with additional sensors `T` present. -/
def Charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A)
    (U : ℝ) : Prop :=
  ∃ h R d : S.I → ℝ, (∀ j, 0 ≤ h j) ∧ (∀ j, 0 ≤ R j) ∧
    (∀ j l, WidthLE (S.z j l) (h j)) ∧
    (∀ j, (S.tent j).ValidCut (d j)) ∧
    ∀ (T : Sensors (𝓞 K) L) (a : ℝ), 0 ≤ a →
      (S ++ T).bar V P - (S.lower (fun j => a * (h j + R j)) ++ T).bar V P ≤
      a * (U - 4 * ∑ j, exp (-R j) / d j)

/-- Sensor laws used for Activation. -/
class Law : Prop where
  tendsto {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P))
  /-- Domination of positive parts, sensor by sensor. -/
  mono {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (V : View Plane L) (P : Pricing R A) {S T : Sensors R L}
      (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
        ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.bar V P ≤ T.bar V P
  convex {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P)
  exists_charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U
  /-- Product formula comparison at pressure level. `B` supplies limiting
  upper bounds on the finite-place side; see above for shift and penalties. -/
  pf {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h R M c : ℝ}
      {d : T.I → ℝ} {D : Finset (FinPlace K)} {B : D → ℝ}
      (old : S.Charged V (H.global i) U)
      (hh : 0 ≤ h) (hR : 0 ≤ R)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (cut : ∀ j, (T.tent j).ValidCut (d j))
      (hm : M = ∑ v : D, v.val.place.weight)
      (hM : 0 < M) (hc : 0 < c)
      (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          (S ++ T).price V (p.pricing ht) t ≤ B v + ε) :
    M * (S ++ T.lower (fun _ => c / M * (h + R))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (U + 4 * ∑ j, exp (-R) / d j)

variable [Law] {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
  (S : Sensors R L)

lemma bar_append_mono (V : View Plane L) (P : Pricing R A) {T T' : Sensors R L}
    (h : ∀ j, (∀ x, (T.tent j).W x ≤ 0) ∨ ∃ t, T'.Has (T.z j) t ∧
      ∀ x, (T.tent j).W x ≤ max (t.W x) 0) :
    (S ++ T).bar V P ≤ (S ++ T').bar V P := by
  apply Law.mono
  rintro (j | j)
  · exact .inr ⟨_, (S.has j).inl _, fun _ => le_max_left ..⟩
  rcases h j with h | ⟨_, h, h'⟩
  · exact .inl h
  · exact .inr ⟨_, h.inr _, h'⟩

lemma bar_append_le (V : View Plane L) (P : Pricing R A) {T : Sensors R L}
    (h : ∀ j x, (T.tent j).W x ≤ 0) :
    (S ++ T).bar V P ≤ S.bar V P := by
  apply Law.mono
  rintro (j | j)
  · exact .inr ⟨_, S.has j, fun _ => le_max_left ..⟩
  · exact .inl (h j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
