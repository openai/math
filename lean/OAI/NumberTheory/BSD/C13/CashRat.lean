module

public import OAI.NumberTheory.RankCircuits.Cash

/-!
Optional `cash` support for mixed ℚ/ℝ comparisons occurring e.g. in rational widths.

Use `import OAI.NumberTheory.BSD.C13.CashRat`, `open scoped OAI.NumberTheory.BSD.CashRat`. Supply
`cash over ℝ` (or simply `cash` with an ℝ-valued goal). This enables
embedding ℚ constraints via `(↑) : ℚ → ℝ` and rules for pushing that cast
inside basic rational arithmetic expressions.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.CashRat

noncomputable scoped instance : RankCircuits.Cash.Embedding ℚ ℝ where
  order := inferInstance
  send x := x
  mono := fun _ _ h => Rat.cast_lt.mpr h

variable (x y : ℚ)

@[scoped cash_rule] theorem castZero : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
@[scoped cash_rule] theorem castOne : ((1 : ℚ) : ℝ) = 1 := Rat.cast_one
@[scoped cash_rule] theorem castNum (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : ℚ) : ℝ) = n := Rat.cast_ofNat _

@[scoped cash_rule] theorem castAdd : ((x+y : ℚ) : ℝ) = x+y := Rat.cast_add x y
@[scoped cash_rule] theorem castNeg : ((-x : ℚ) : ℝ) = -(x : ℝ) := Rat.cast_neg x

@[scoped cash_rule] theorem castSub : ((x-y : ℚ) : ℝ) = x-y := Rat.cast_sub x y
@[scoped cash_rule] theorem castMul : ((x*y : ℚ) : ℝ) = x*y := Rat.cast_mul x y
@[scoped cash_rule] theorem castDiv : ((x/y : ℚ) : ℝ) = x/y := Rat.cast_div x y
@[scoped cash_rule] theorem castInv : ((x⁻¹ : ℚ) : ℝ) = (x : ℝ)⁻¹ := Rat.cast_inv x
@[scoped cash_rule] theorem castPow (n : ℕ) :
    ((x^n : ℚ) : ℝ) = (x : ℝ)^n := Rat.cast_pow x n
@[scoped cash_rule] theorem castZPow (n : ℤ) :
    ((x^n : ℚ) : ℝ) = (x : ℝ)^n := Rat.cast_zpow x n
@[scoped cash_rule] theorem castAbs :
    ((|x| : ℚ) : ℝ) = |(x : ℝ)| := Rat.cast_abs x
@[scoped cash_rule] theorem castMax :
    ((max x y : ℚ) : ℝ) = max (x : ℝ) y := Rat.cast_max x y
@[scoped cash_rule] theorem castMin :
    ((min x y : ℚ) : ℝ) = min (x : ℝ) y := Rat.cast_min x y

@[scoped cash_rule] theorem castNat (n : ℕ) : ((n : ℚ) : ℝ) = n := Rat.cast_natCast n
@[scoped cash_rule] theorem castInt (n : ℤ) : ((n : ℚ) : ℝ) = n := Rat.cast_intCast n
@[scoped cash_rule] theorem ratCast : RatCast.ratCast x = (x : ℝ) := rfl

@[scoped cash_rule] theorem smul (y : ℝ) : x • y = x * y := Rat.smul_def x y

@[scoped cash_rule] theorem decimalNeg (m d : ℕ) :
    ((OfScientific.ofScientific m true d : ℚ) : ℝ) = m / 10^d := by
  simp [Lean.Grind.LawfulOfScientific.ofScientific_def]

@[scoped cash_rule] theorem decimalPos (m d : ℕ) :
    ((OfScientific.ofScientific m false d : ℚ) : ℝ) = m * 10^d := by
  simp [Lean.Grind.LawfulOfScientific.ofScientific_def]

end OAI.NumberTheory.BSD.CashRat
