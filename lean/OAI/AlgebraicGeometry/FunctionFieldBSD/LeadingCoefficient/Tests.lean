module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Frame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Length

/-!
# Twisted length tests, tame shape

T(v) is geometric Kummer (fiber of multiplication by v) with
geometric Frobenius TΦ. In the ℓ ≠ p case we use tests asserting:
concentration in [1,2]; finiteness; and a valuation formula for the
twisted fixed points.

`pass F ℓ m w` tests a frame F at the special parameter z=1+ℓ^m
and precision m². It uses the value w = v_ℓ(L(z)).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open OAI.NumberTheory.Transcendence Sel

variable (F : Frame)

abbrev T (v : ℕ) := F.geo.mf v

abbrev TΦ (v : ℕ) : T F v ⟶ₖ T F v := F.Φ.mf v

def twist (v z : ℕ) (i : ℤ) : (T F v).H i →+ (T F v).H i :=
  .id _ - z • (TΦ F v).H i

def probe (ℓ m : ℕ) := 1 + ℓ^m

variable (ℓ m : ℕ) (w : ℤ)

structure Tame : Prop where
  fin (k : ℕ) (hk : 0 < k) (i : ℤ) : Finite ((T F (ℓ^k)).H i)
  outside (k : ℕ) (hk : 0 < k) (i : ℤ) (h : i ≠ 1) (h' : i ≠ 2) :
    Subsingleton ((T F (ℓ^k)).H i)

def pass : Prop :=
  len ℓ (twist F (ℓ^(m^2)) (probe ℓ m) 1).ker -
    len ℓ (twist F (ℓ^(m^2)) (probe ℓ m) 2).ker = w

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
