module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs

/-!
# Prices to evaluate pressures

Packages a coefficient ring map with unit-ball image with an ordinary plane price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Data to evaluate the pressure of Bose systems with coefficients in `R` (and weights
over the possibly larger field `K`). The integral-map condition is needed so tap-rule
operations remain valid when the price charges for scalars. -/
structure Pricing (R K : Type) [CommRing R] [Field K] where
  v : AbsoluteValue K ℝ
  price : PlanePrice v
  map : R →+* K
  integral (r : R) : v (map r) ≤ 1

variable {R K : Type} [CommRing R] [Field K]

/-- Evaluate pressure with coefficients already in a field, using a cold price. -/
def ColdPrice.pricing (P : ColdPrice K) : Pricing K K where
  v := trivAV K
  price := P.toPrice
  map := .id K
  integral r := by
    classical
    change (if r = 0 then 0 else (1 : ℝ)) ≤ 1
    split <;> simp

/-- Change coefficient ring. -/
def Pricing.comp {R' : Type} [CommRing R'] (P : Pricing R K) (f : R' →+* R) : Pricing R' K where
  v := P.v
  price := P.price
  map := P.map.comp f
  integral r := P.integral (f r)

end OAI.NumberTheory.ExtendedRiemannHypothesis
