module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
/-!
# Uniform growth bounds

The size parameter `u : α → ℝ` may be arbitrarily reindexed; all bounds are
uniform on `α`, not eventual. Effective parameter is `1 + |u i|`;
e.g. combining parameters use `fun i => |u i| + ell (v i)`.

* `Lin u f` : `|f|` has at most linear growth
* `Poly u f` : `|f|` has at most polynomial growth
* `ExpLin u f` : `log(1 + |f|)` has at most linear growth
* `Moderate u f` : `log(1 + |f|)` has at most polynomial growth

Polynomial allowances are bundled in `Growth` for convenience; one can
increase any such allowance to an actual polynomial with nonnegative
coefficients (on nonnegative arguments), via `Growth.power`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


/-- Logarithmic size. -/
def ell (x : ℝ) : ℝ := Real.log (1 + |x|)

theorem ell_nonneg (x : ℝ) : 0 ≤ ell x :=
  Real.log_nonneg (by simp)

@[simp] theorem exp_ell (x : ℝ) : Real.exp (ell x) = 1 + |x| :=
  Real.exp_log (by positivity)

/-- Monotone nonnegative allowance of at most polynomial growth. -/
structure Growth where
  toFun : ℝ → ℝ
  nonneg' : ∀ x, 0 ≤ toFun x
  mono' : Monotone toFun
  power' : ∃ n : ℕ, ∀ x, 0 ≤ x → toFun x ≤ (2 + x)^n

def Growth.eval (P : Growth) : ℝ → ℝ := P.toFun

instance : CoeFun Growth (fun _ => ℝ → ℝ) := ⟨Growth.eval⟩

namespace Growth

variable (P : Growth)

theorem nonneg (x : ℝ) : 0 ≤ P x := P.nonneg' x

theorem mono : Monotone P := P.mono'

@[gcongr] theorem mono_apply {x y : ℝ} (h : x ≤ y) : P x ≤ P y := P.mono h

theorem power : ∃ n : ℕ, ∀ x, 0 ≤ x → P x ≤ (2 + x)^n := P.power'

end Growth

variable {α : Type*}

/-- At most linear growth, uniform in the index. -/
def Lin (u f : α → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ C * (1 + |u i|)

/-- At most polynomial growth, uniform in the index. -/
def Poly (u f : α → ℝ) : Prop :=
  ∃ P : Growth, ∀ i, |f i| ≤ P |u i|

/-- At most exponential growth (`exp (O(1+|u|))`), uniform in the index. -/
def ExpLin (u f : α → ℝ) : Prop :=
  Lin u (fun i => ell (f i))

/-- At most exponential-polynomial growth (`exp(poly(1+|u|))`), uniform in the index. -/
def Moderate (u f : α → ℝ) : Prop :=
  Poly u (fun i => ell (f i))

open Lean Meta Qq Mathlib.Meta.Positivity

/-- Positivity of `ell` and Growth allowances. -/
@[positivity ell _, Growth.eval _ _]
meta def boundPos : PositivityExt where
  eval {u α} _zα pα? e := match pα? with
    | none => pure .none
    | some _ => do
      match u, α, e with
      | 0, ~q(ℝ), ~q(ell $x) =>
        assertInstancesCommute
        pure (.nonnegative q(ell_nonneg $x))
      | 0, ~q(ℝ), ~q(Growth.eval $p $x) =>
        assertInstancesCommute
        pure (.nonnegative q(Growth.nonneg $p $x))
      | _, _, _ => throwError "not ell or Growth"

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
