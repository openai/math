module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Defs

/-!
# Tag certificates

As in ERH "Frobenius and the pressure of a product", certificates record how
much a signal can be lowered in local pressure comparisons. The tags are natural
numbers. The counting bound on a tag is not built into the certificate, only
needed at the pressure theorem (`n ≤ p`). A certificate at a high tag, even
above `p`, can be used at any smaller tag.

We implement only the product rules for **constant profiles**, as needed in
"From spectral cuts to finite certificates". The two-sided product rule has positivity constraints
including zero constant term for one of the input signals; these will simplify
the formal series substitutions in the comparison. In the application, that input
is a row variable.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X : Type} [CommRing R]

/-- Tag certificate. -/
inductive Tag (T : Bose R L X) (p : ℕ) : ℕ → Signal R L X → PL → Prop
  /-- No gain. -/
  | bottom {x f} : Tag T p 0 x f
  /-- Actual read. -/
  | read {n x f} (hx : T.Read x f) : Tag T p n x f
  /-- Divisible by p. -/
  | dvd {n x f} (hx : (p : Signal R L X) ∣ x) : Tag T p n x f
  /-- Frobenius congruence and actual read. -/
  | frob {x z} {f g : PL} (hz : T.Read z g) (h : (p : Signal R L X) ∣ x ^ p - z)
      (hfg : ∀ P, p * f P ≤ g (p • P)) :
      Tag T p 1 x f
  | add {n x y f g} (hx : Tag T p n x f) (hy : Tag T p n y g) :
      Tag T p n (x + y) (f ⊓ g)
  | sup {n x f g} (hf : Tag T p n x f) (hg : Tag T p n x g) :
      Tag T p n x (f ⊔ g)
  | mono {n x f g} (hx : Tag T p n x f) (h : g ≤ f) : Tag T p n x g
  | smul {n x f} (hx : Tag T p n x f) (r : R) : Tag T p n (r • x) f
  /-- One-sided product. -/
  | mul {n x y c} (hx : Tag T p n x (.const c)) (hy : T.Taps y 0) :
      Tag T p n (x * y) (.const c)
  /-- Add tags by the paired-phase argument. -/
  | mul_add {a b x y c} {u : Pair}
      (hx : Tag T p a x (.const c)) (hy : Tag T p b y (.const c))
      (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c)
      (hx0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
      (hu : T.Taps x u) (huc : c ≤ u.b) :
      Tag T p (a + b) (x * y) (.const c)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
