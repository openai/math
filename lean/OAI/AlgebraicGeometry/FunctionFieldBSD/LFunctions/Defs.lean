module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# A little rational function API

We keep representatives, normalized to be 1 at zero, for working across
rings (not always fields). Ghost coordinates = log derivative.
-/

@[expose] public section
noncomputable section
open Polynomial

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

@[ext]
structure PolyFrac (R : Type*) [CommRing R] where
  num : Polynomial R
  den : Polynomial R
  num0 : num.eval 0 = 1
  den0 : den.eval 0 = 1

namespace PolyFrac

section
variable {R S : Type*} [CommRing R] [CommRing S]

def map (i : R →+* S) (L : PolyFrac R) : PolyFrac S where
  num := L.num.map i
  den := L.den.map i
  num0 := by rw [← map_zero i, eval_map_apply, L.num0, map_one]
  den0 := by rw [← map_zero i, eval_map_apply, L.den0, map_one]

def Cross (L M : PolyFrac R) : Prop :=
  L.num * M.den = M.num * L.den

def ofPoly (p : Polynomial R) (h : p.eval 0 = 1) : PolyFrac R :=
  ⟨p,1,h,eval_one⟩

instance : One (PolyFrac R) := ⟨ofPoly 1 eval_one⟩
instance : Mul (PolyFrac R) := ⟨fun L M =>
  ⟨L.num * M.num, L.den * M.den,
    by rw [eval_mul,L.num0,M.num0,one_mul],
    by rw [eval_mul,L.den0,M.den0,one_mul]⟩⟩

instance : Inv (PolyFrac R) := ⟨fun L => ⟨L.den,L.num,L.den0,L.num0⟩⟩

instance : CommMonoid (PolyFrac R) where
  mul_assoc x y z := PolyFrac.ext (mul_assoc x.num ..) (mul_assoc x.den ..)
  mul_comm x y := PolyFrac.ext (mul_comm x.num ..) (mul_comm x.den ..)
  mul_one x := PolyFrac.ext (mul_one x.num) (mul_one x.den)
  one_mul x := PolyFrac.ext (one_mul x.num) (one_mul x.den)

def series (L : PolyFrac R) : PowerSeries R :=
  (L.num : PowerSeries R) * (L.den : PowerSeries R).invOfUnit 1

/-- Logarithmic derivative L'/L. -/
def logDer (L : PolyFrac R) : PowerSeries R :=
  (PowerSeries.derivative (R := R) L.series) * (L⁻¹).series

def ghost (L : PolyFrac R) (n : ℕ) : R :=
  PowerSeries.coeff n (PowerSeries.X * L.logDer)

end

variable {K : Type*} [Field K]

/-- Evaluation using the given representative (0 when its denominator vanishes). -/
def eval (L : PolyFrac K) (x : K) : K :=
  L.num.eval x / L.den.eval x

/-- Order and leading coefficient in the variable 1−X. -/
def IsLead (L : PolyFrac K) (r : ℤ) (a : K) : Prop :=
  ∃ (m n : ℕ) (P Q : Polynomial K),
    L.num = (1-X)^m * P ∧ L.den = (1-X)^n * Q ∧
    P.eval 1 ≠ 0 ∧ Q.eval 1 ≠ 0 ∧
    r = (m : ℤ) - n ∧ a = P.eval 1 / Q.eval 1

end OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
