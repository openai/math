module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecBasic

/-! # Tagged polynomials

Scalar amplitudes in the quartet (logic or replay) WKB calculation of Part V.
Alongside ordinary variables (rescaled coordinates, harmonic parameters, ...)
use four slots of "tags" (derivative labels on modulating factors).
The factors themselves needn't be polynomials!

* `Tagged.Shape d s p`: a complex polynomial in ordinary real variables,
  multilinear in the tag slots `s`, using tag indices below `d`.
* `Fits l s p`: degree standard at `l` suffices.
* `Quality l s r p`: additionally cost at least `r`, i.e., at unit-cost inputs
  the result is bounded by wavelength to that power (up to subpower losses).
* `Good T s r p`: a shared calculus. We need both cost estimates and
  exact algebraic closure (computability; polynomiality on reader arcs).
  `T` is a graded ring test, with an auxiliary row parameter; this lets us
  express and propagate all three kinds of bounds in parallel on the symbolic
  expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.LocalTactic

open Ultra

abbrev Tags := Fin 4 → ℕ → ℂ

/-- Type of the scalar expressions. -/
abbrev P (ι : Type) := (ι → ℝ) → Tags → ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A bounded-degree polynomial, separately complex-linear in exactly
the specified tag slots, using only low tag indices. -/
structure Shape (d : ℕ) (s : Finset (Fin 4)) (p : P ι) : Prop where
  poly (t) : Taylor.IsPoly d (p · t)
  low (x) {t t' : Tags} (e : ∀ i ∈ s, ∀ n < d, t i n = t' i n) : p x t = p x t'
  map_add (x t) {i} (hi : i ∈ s) (u v) :
    p x (Function.update t i (u + v)) =
      p x (Function.update t i u) + p x (Function.update t i v)
  map_smul (x t) {i} (hi : i ∈ s) (a : ℂ) (u) :
    p x (Function.update t i (a • u)) = a * p x (Function.update t i u)

/-- Derivative in an ordinary variable. -/
def diff (a : ι) (p : P ι) : P ι :=
  fun x t => pd a (p · t) x

/-- Raise tags in one slot by 1. -/
def shift (i : Fin 4) (p : P ι) : P ι :=
  fun x t => p x (Function.update t i (fun n => t i (n+1)))

def Fits (l : ℕ) (s : Finset (Fin 4)) (p : Hy (P ι)) : Prop :=
  ∃ d : Hy ℕ, Std l d ∧ Ev (Shape d s p)

def Quality [Scale] (l : ℕ) (s : Finset (Fin 4)) (r : Hy ℝ)
    (p : Hy (P ι)) : Prop :=
  Fits l s p ∧
  ∀ {x : Hy (ι → ℝ)} {t : Hy Tags},
    ‖x‖ ≲[sub] 1 →
    (∀ i : Hy (Fin 4), ∀ n : Hy ℕ, Std l n → ‖t i n‖ ≲[sub] 1) →
    ‖p x t‖ ≲[sub] hh ^ r

open Feas in
/-- Evaluation at computable inputs is computable.
Typically used with well-formedness through degree standard at `l`. -/
def RunsP (l : ℕ) (plan : Plan) (W : Work) (p : Var (P ι)) : Prop :=
  ∀ {x : Var (ι → ℝ)} {t : Var Tags},
    Comp plan W x →
    (∀ i : Hy (Fin 4), ∀ n : Hy ℕ, Std l n → Comp plan W (t i n)) →
    Comp plan W (p x t)

/-! ### Graded ring tests -/

/-- Auxiliary parameter (an arc parameter or workload row). -/
class Row (_i : UIdx) where
  val : ℝ
  nat : ℕ
  deriving Nonempty

/-- Like `Hy`, with an auxiliary parameter. -/
abbrev TV (E : Sort*) := [i : UIdx] → [Row i] → E

def OnRows (a p : TV Prop) : Prop :=
  Ev (∀ [Row inferInstance], a → p)

open scoped ComplexConjugate

/-- A scalar test (`ok r z`) compatible with ordinary arithmetic
(graded: multiply adds costs), including sums standard at `l`. -/
structure Test (l : ℕ) where
  active : TV Prop
  ok : Hy ℝ → TV ℂ → Prop
  loc : Local₂ l @ok
  change' {r} {x y : TV ℂ} : ok r x → OnRows active (x = y) → ok r y
  lower' {r t : Hy ℝ} {x : TV ℂ} : ok r x → Ev (t ≤ r) → ok t x
  zero' {r} : ok r 0
  rat' {q : Hy ℚ} : Std l q → ok 0 q
  I' : ok 0 Complex.I
  conj' {r} {x : TV ℂ} : ok r x → ok r (conj x)
  add' {r} {x y : TV ℂ} : ok r x → ok r y → ok r (x + y)
  mul' {r t : Hy ℝ} {x y : TV ℂ} : ok r x → ok t y → ok (r + t) (x * y)

def Test.On {l : ℕ} (T : Test l) (p : TV Prop) : Prop :=
  OnRows T.active p

/-- Well-formed symbolic expressions of standard degree, whose values
at inputs passing the test at cost 0 pass the test at cost `r`. -/
def Good {l : ℕ} (T : Test l) (s : Finset (Fin 4)) (r : Hy ℝ)
    (p : TV (P ι)) : Prop :=
  (∃ d : Hy ℕ, Std l d ∧ T.On (Shape d s p)) ∧
  ∀ {x : TV (ι → ℝ)} {t : TV Tags},
    (∀ j : Hy ι, T.ok 0 (x j)) →
    (∀ i : Hy (Fin 4), ∀ n : Hy ℕ, Std l n → T.ok 0 (t i n)) →
    T.ok r (p x t)

variable {l : ℕ}

theorem good_local (T : Test l) (s : Finset (Fin 4)) :
    Local₂ l (Good (ι := ι) T s) := by show_local [T.loc]

theorem quality_local [Scale] (h : l ≤ Param.YY) (s : Finset (Fin 4)) :
    Local₂ l (Quality (ι := ι) l s) := by
  show_local <;> exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged
