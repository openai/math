module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Plate
public import Mathlib.Data.Int.Interval

/-!
# The non-catalytic compression result

The theorem takes an input tensor of bounded `Sim` complexity.
In particular this gives one trivalent network, with SIMD repetition
and an interface of pins each also SIMD (lane-addressed bits).

The network tensor times any power of two (in a wide range) can be
replaced by a signed sum of power-of-two weights times plate networks,
up to a high-precision two-ended error. Moreover the sum has an
`Easy` coefficient kernel of low complexity. All pin values are quantified
last: the replacement is a tensor approximation, not dependent on pins.

The existence theorem `exists_noncat` supplies this replacement
under the hypothesis `Step k`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
namespace Params

/-- Type of exponents of absolute value ≤ n. -/
abbrev ExpRange (n : ℕ) : Type := Set.Icc (-(n:ℤ)) (n:ℤ)

variable (p : Params)

abbrev InExp := ExpRange (p.S^2)
abbrev OutExp := ExpRange (10*p.c*p.E)

def compressCost := powS p.n 1 1 (-9/10) (1-p.a)

def Noncat : Prop :=
  ∀ (P : Type) [Fintype P], Fintype.card P * p.H ≤ p.S →
    ∀ (x : (p.Lanes → P → Bool) → ℚ) (u : ℕ), Sim u x → u * p.H ≤ p.S →
    ∃ (A V : Type) (_ : Fintype A) (_ : Fintype V)
      (lut : Plate.LUT p)
      (cf : p.InExp × p.OutExp × Plate.Typed p A V (P × p.Hi) → ℚ),
      Fintype.card A * p.q * hpow p.n (15/100) ≤ p.T * p.P ∧
      Fintype.card V ≤ Fintype.card A * p.portCount ∧
      Easy p.compressCost cf ∧
      ∀ (j : p.InExp) (y : p.Lanes → P → Bool), Through (3*p.c*p.E)
        (2^j.1 * x y)
        (∑ j' : p.OutExp, ∑ pl, cf (j,j',pl) * 2^j'.1 * pl.1.eval lut (p.pins y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
