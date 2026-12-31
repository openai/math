module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits

/-!
# Sampling

An arithmetic sample of an action represents it in a form meter,
matching height and fee. No compatibility beyond the two numbers
needed. Directly compare samples via `Pays`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve

variable {k L : Type} [Field k] [Ring L] [Algebra k L]
variable {R : Arith} (s : k →+* R.k) (ℓ : TorsionLength R)

def Form.fee {X : R.G} (A : Form X) (x : R.End s X) : ℝ :=
  (ℓ.pole A A (KEnd.hom x)).toReal / R.rank X

namespace TorsionLength

structure Sample {B : Type} [CommRing B] [Algebra k B]
    (m : Meter k L) (fee : L → ℝ) (ρ : B →ₐ[k] L) where
  X : R.G
  form : Form X
  action : B →ₐ[k] R.End s X
  rat (b) : (form.meter s).rat (action b)
  height (b) : m.height (ρ b) = (form.meter s).height (action b)
  cost (b) : fee (ρ b) = form.fee s ℓ (action b)

structure Pays : Prop where
  bound {X : R.G} (A : Form X) {x} (hx : (A.meter s).rat x) :
    0 ≤ A.fee s ℓ x ∧ A.fee s ℓ x ≤ (A.meter s).height x
  mul {X : R.G} (A : Form X) {x y} (hx : (A.meter s).rat x) (hy : (A.meter s).rat y) :
    A.fee s ℓ (x * y) ≤ A.fee s ℓ x + A.fee s ℓ y
  prices {L B : Type} [Ring L] [Algebra k L] [CommRing B] [Algebra k B]
    {m : Meter k L} {fee : L → ℝ} {r : Reading k L B}
    (hr : r.OK m) (hm : Trop.ManyUnits k B)
    (sample : ∀ n, ℓ.Sample s m fee (r.eval n)) : ∃ a, r.Prices fee a

end TorsionLength
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
