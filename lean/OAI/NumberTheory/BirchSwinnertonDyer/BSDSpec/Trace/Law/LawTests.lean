module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Space and tests in the joint Frobenius law

Part of the specification in `Law`. Sharp polynomial discrepancies.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law

open MeasureTheory Filter
open scoped ComplexConjugate

/-- Unordered d-tuples on the circle, in elementary symmetric coordinates. -/
abbrev Spectra (d : ℕ) :=
  ↥({a : ℕ → ℂ | ∃ s : Multiset ℂ, s.card = d ∧ (∀ z ∈ s, ‖z‖ = 1) ∧
    ∀ k, a k = s.esymm k})

/-- Conjugacy classes of D, discrete. -/
structure Classes (D : Type) [Group D] where
  val : ConjClasses D

variable {I D : Type} [Group D]

def cl (g : D) : Classes D := ⟨ConjClasses.mk g⟩
def Classes.out (C : Classes D) : D := Quotient.out C.val

instance : TopologicalSpace (Classes D) := ⊥
instance : MeasurableSpace (Classes D) := borel _

abbrev Space (d : I → ℕ) (D : Type) [Group D] :=
  ((i : I) → Spectra (d i)) × Classes D

variable {d : I → ℕ}

/-- One elementary symmetric coefficient or its conjugate. -/
structure Letter (I : Type) where
  i : I
  k : ℕ
  conjugate : Bool

def Letter.eval (a : Letter I) (y : Space d D) : ℂ :=
  let z := (y.1 a.i).val a.k
  if a.conjugate then conj z else z

/-- Monomial. -/
def eval (l : List (Letter I)) (y : Space d D) : ℂ :=
  (l.map (·.eval y)).prod

def height (w : I → ℕ) (l : List (Letter I)) : ℕ :=
  (l.map (fun a => a.k * w a.i)).sum

def size (d : I → ℕ) (l : List (Letter I)) : ℕ :=
  (l.map (fun a => (d a.i).choose a.k)).prod

/-- Polynomials in the characteristic coefficients and conjugates,
with coefficients that can be arbitrary class functions. -/
def tests (d : I → ℕ) (D : Type) [Group D] : Submodule ℂ (Space d D → ℂ) :=
  Submodule.span ℂ {f | ∃ (l : List (Letter I)) (b : Classes D → ℂ),
    f = fun y => eval l y * b y.2}

/-- A monomial times an ordinary character of D. -/
def term (l : List (Letter I)) (τ : Rho D) (y : Space d D) : ℂ :=
  eval l y * τ.char y.2.out

variable {K : Type} [Field K] [NumberField K]
  (F : Frame K) (E : IntermediateField ℚ ℂ) (w : I → ℕ)
  (x : F.V → Space d D) (μ : Measure (Space d D))

/-- Mean after multiplying by the regular character. -/
def regMean (f : Space d D → ℂ) : ℂ :=
  ∫ y, f y * (Set.indicator {cl (1 : D)} (fun _ => (Nat.card D : ℂ)) y.2) ∂μ

/-- Admissible coefficient field for one term. -/
def Admissible (l : List (Letter I)) (τ : Rho D)
    (E' : IntermediateField ℚ ℂ) : Prop :=
  FiniteDimensional ℚ E' ∧
  ∀ᶠ v in cofinite, ((F.q v : ℝ) ^ ((height w l : ℝ) / 2) : ℝ) *
    term l τ (x v) ∈ E'

/--
Charge one term using its admissible coefficient field.

With n the dimension and h the weight of the corresponding tensor
representation, and r the mean with regular character inserted:
`[K:ℚ]^2 * (n−r)^2 * [E':ℚ] * (h/2)`.
-/
def charge (K : Type) [Field K] [NumberField K] (w : I → ℕ)
    (μ : Measure (Space d D)) (l : List (Letter I)) (τ : Rho D)
    (E' : IntermediateField ℚ ℂ) : ℝ :=
  let n := size d l * τ.dim
  let r := regMean μ (term l τ)
  (Module.finrank ℚ K : ℝ) ^ 2 * ((n : ℝ) - r.re) ^ 2 *
    (Module.finrank ℚ E' : ℝ) * ((height w l : ℝ) / 2)

/-- Complex linear combinations of terms of charge ≤ Z. -/
def budgeted (Z : ℝ) : Submodule ℂ (Space d D → ℂ) :=
  Submodule.span ℂ {f | ∃ l τ E',
    Admissible F w x l τ E' ∧ charge K w μ l τ E' ≤ Z ∧ f = term l τ}

/-- Discrepancy conclusions for the polynomial tests. -/
structure Rates : Prop where
  /-- Can always use the original coefficient field extended by character values. -/
  admitted (l : List (Letter I)) (τ : Rho D) :
    Admissible F w x l τ (E ⊔ IntermediateField.adjoin ℚ (Set.range τ.char))
  /-- In particular the regular mean r makes sense as a natural multiplicity
  bounded by n and no less than the ordinary mean. -/
  multiplicities (l : List (Letter I)) (τ : Rho D) :
    ∃ m r : ℕ, m ≤ r ∧ r ≤ size d l * τ.dim ∧
      (∫ y, term l τ y ∂μ) = (m : ℂ) ∧ regMean μ (term l τ) = (r : ℂ)
  /-- Every test covered. -/
  covers (f : Space d D → ℂ) :
    f ∈ tests d D → ∃ Z ≥ 0, f ∈ budgeted F w x μ Z
  /-- Rate with the indicated charge bound, allowing any finite changes,
  thus also omissions. In `SeqGoal`, take B=(Z+1)/2. -/
  bound (Z : ℝ) (f : Space d D → ℂ) :
    0 ≤ Z → f ∈ budgeted F w x μ Z → Continuous f ∧
    ∀ c : F.V → ℂ, (∀ᶠ v in cofinite, c v = f (x v)) →
      Sums.Rate (Sums.aggregate F.q c) 0 0 (∫ y, f y ∂μ) Z

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law
