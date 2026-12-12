module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Integral

/-!
# Principle of phase reduction along a certificate

This file gives the interface. We use `Good` to express resilience of
the hot ≤ cold pressure bound, so that we can do the reductions for
one factor at a time. Intuitively a good weight is one constructed from
factors which can be reduced to integral factors at negligible cost. We
capture this semantically, not by keeping track of a derivation tree,
and universally — to allow adjoining masks and paired rows.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

section
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

/-- A weight integral at all hot prices under consideration. -/
def Integral (D : LocalData R K p) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃t P H⦄, D.Admissible t P H → ∀ l, IntegralSeries P.v (w l)

/-- A weight for which the desired pressure bound holds, even in larger
systems and after insertion of arbitrary integral factors.

See `Good.one`, `Good.rename` and `Good.balanced` in `Tag.Good`. -/
def Good [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃v : BoseWeight K L Y⦄, D.Integral v →
      D.Balanced U (BoseWeight.rename e w * v)

end

/-- Phase reduction: can multiply a good weight by a phase from a tag
certificate with a matching test signal. The margin must be uniform in
momentum. A zero constant term in the test ensures that no formal marker
is needed. -/
class PhaseLaw : Prop where
  phase {R K L X : Type} [CommRing R] [Field K] [CharZero K] [Finite L] [Finite X]
    {p : ℕ} [Fact p.Prime] {D : LocalData R K p} {T : Bose R L X}
    {w : BoseWeight K L X} (hw : D.Good T w)
    {n : ℕ} {x y : Signal R L X} {f g : PL} (hx : T.Tag p n x f) (hn : n ≤ p)
    (hy : T.Tapped y g) (hy0 : ∀ l, MvPolynomial.constantCoeff (y l) = 0)
    (gap : ∃ δ : ℝ, 0 < δ ∧ ∀ P, n * D.beta + δ ≤ f P + g (-P)) :
    D.Good T (w * D.phase n (x * y))

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
