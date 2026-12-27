module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real BSD.Bound

namespace BSD.P5

universe i v u

/-- The estimate `price f s b` means one can impose radius `exp s` on the output (on input
unit ball) with loss at most `b`. -/
class Price (C : Type u) [Category.{v} C] [Preadditive C] where
  price {X Y : C} (f : X ⟶ Y) (s b : ℝ) : Prop
  price_id (X : C) : price (𝟙 X) 0 0
  price_zero {X Y : C} (s : ℝ) : price (0 : X ⟶ Y) s 0
  price_mono {X Y : C} {f : X ⟶ Y} {s b s' b'} :
    price f s b → s ≤ s' → b ≤ b' → price f s' b'
  price_neg {X Y : C} {f : X ⟶ Y} {s b} : price f s b → price (-f) s b
  price_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {s b t c} :
    price f s b → price g t c → price (f ≫ g) (s + t) (b + c)
  price_add {X Y : C} {f g : X ⟶ Y} {s b t c r} :
    price f s b → price g t c → exp s + exp t ≤ exp r → price (f + g) r (b + c)

export Price (price price_id price_zero price_mono price_neg price_comp price_add)

/-- Convenient scale greater than or equal to one. -/
noncomputable def pace (t : ℝ) := 1 + |t|

theorem one_le_pace (t : ℝ) : 1 ≤ pace t := le_add_of_nonneg_right (abs_nonneg t)
theorem pace_pos (t : ℝ) : 0 < pace t := lt_of_lt_of_le zero_lt_one (one_le_pace t)

/-- Uniform rapid decay (faster than any exponential in scale). -/
def Flat {ι : Type i} (T : ι → ℝ) (f : ι → ℝ) : Prop :=
  ∀ M : ℝ, ∃ K : ℝ, ∀ i, |f i| ≤ K * exp (-M * pace (T i))

/-- Logarithmic scale, at least one. -/
noncomputable def logpace (t : ℝ) := 1 + log (pace t)

/-- Sublinear scale: linear divided by logarithmic. -/
noncomputable def spiral (t : ℝ) := pace t / logpace t

theorem one_le_logpace (t : ℝ) : 1 ≤ logpace t :=
  le_add_of_nonneg_right (log_nonneg (one_le_pace t))

theorem logpace_pos (t : ℝ) : 0 < logpace t := zero_lt_one.trans_le (one_le_logpace t)

theorem logpace_le_pace (t : ℝ) : logpace t ≤ pace t := by
  rw [logpace, ← le_sub_iff_add_le']
  exact log_le_sub_one_of_pos (pace_pos _)

theorem one_le_spiral (t : ℝ) : 1 ≤ spiral t :=
  (one_le_div (logpace_pos t)).mpr (logpace_le_pace t)

theorem spiral_pos (t : ℝ) : 0 < spiral t := zero_lt_one.trans_le (one_le_spiral t)

theorem spiral_le_pace (t : ℝ) : spiral t ≤ pace t :=
  div_le_self (pace_pos _).le (one_le_logpace _)

theorem spiral_mul_logpace (t : ℝ) : spiral t * logpace t = pace t :=
  div_mul_cancel₀ _ (logpace_pos t).ne'

/-- Subquadratic growth of a real-valued family: quadratic divided by log. -/
def Subquad {ι : Type i} (T : ι → ℝ) (f : ι → ℝ) : Prop :=
  ∃ K : ℝ, ∀ i, |f i| ≤ K * (spiral (T i) * pace (T i))

/-- Sublinear growth: linear divided by log. -/
def Sublin {ι : Type i} (T : ι → ℝ) (f : ι → ℝ) : Prop :=
  ∃ K : ℝ, ∀ i, |f i| ≤ K * spiral (T i)

/-- Index for generalizing closure rules. -/
inductive Rate where
  | lin
  | subq
  | poly

/-- Growth appropriate to a given rate. -/
def Rate.Allows {ι : Type i} : Rate → (ι → ℝ) → (ι → ℝ) → Prop
  | .lin => Lin
  | .subq => Subquad
  | .poly => Poly

variable {ι : Type i} {C : Type u} [Category.{v} C] [Preadditive C] [Price C] {X Y : ι → C}

/-- Price at any fixed exponential tolerance with log radius growing at given rate. -/
def Affordable (R : Rate) (T : ι → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ M : ℝ, ∃ s : ι → ℝ, R.Allows T s ∧ ∀ i, price (f i) (s i) (exp (-M * pace (T i)))

/-- Linear log radius at any fixed exponential tolerance.
Not to be confused with joint tameness or with the stronger bound with polynomial
dependence on precision. -/
abbrev Cheap (T : ι → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  Affordable .lin T f

/-- Subquadratic log radius at any fixed exponential tolerance. -/
abbrev SubQ (T : ι → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  Affordable .subq T f

/-- Polynomial log radius at any fixed exponential tolerance. -/
abbrev Mild (T : ι → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  Affordable .poly T f

open Lean Meta Qq Mathlib.Meta.Positivity

@[positivity pace _, logpace _, spiral _]
meta def pacePos : PositivityExt where
  eval {u α} _zα pα? e := match pα? with
    | none => pure .none
    | some _ => do
      match u, α, e with
      | 0, ~q(ℝ), ~q(pace $x) =>
        assertInstancesCommute
        pure (.positive q(pace_pos $x))
      | 0, ~q(ℝ), ~q(logpace $x) =>
        assertInstancesCommute
        pure (.positive q(logpace_pos $x))
      | 0, ~q(ℝ), ~q(spiral $x) =>
        assertInstancesCommute
        pure (.positive q(spiral_pos $x))
      | _, _, _ => throwError "not pace/logpace/spiral"

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
