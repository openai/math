module

public import OAI.ArithmeticGeometry.Langlands.LetterDefs
public import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchDefs

/-!
# Readings on a finite alphabet

A test transaction (to be constructed) imposes a profile on a reading in an apartment.
Profiles use frequency argument in `Plane`, depth in *logarithmic units*. Positive part
is understood.

We package the data needed to specify readings (digit, branch and physical, aka untilt)
uniformly. They are functions from depth to the scalar linear kernel condition there, on
coefficient vectors indexed by the alphabet. Weight is the factor in the simple cost bound,
e.g., number of digits tested.

A valid reading is representable up to each finite cap by finitely many digit rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped ENNReal

/-- `AinfC p`-linear reading on the finite symbol type `X`. -/
structure Reading (p : ℕ) [Fact p.Prime] (X : Type) where
  ball : ℝ → Submodule (AinfC p) (X → AinfC p)
  weight : ℝ

attribute [ext] Reading

namespace Reading

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
local notation "R" => AinfC p
variable {X Y : Type} [Finite X]
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]

/-- Pullback along a linear map. -/
def comap (r : Reading p Y) (f : (X → R) →ₗ[R] (Y → R)) : Reading p X where
  ball d := (r.ball d).comap f
  weight := r.weight

/-- Scalar linear combination of coefficients with prescribed values of the letter. -/
@[no_expose]
def combine (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
    (y : X → M) : (X → AinfC p) →ₗ[AinfC p] M where
  toFun z := ∑ᶠ x, z x • y x
  map_add' z w := by
    let _ := Fintype.ofFinite X
    simp [finsum_eq_sum_of_fintype, add_smul, Finset.sum_add_distrib]
  map_smul' a z := by
    let _ := Fintype.ofFinite X
    simp [mul_smul, finsum_eq_sum_of_fintype, Finset.smul_sum]

theorem combine_apply (y : X → M) (z : X → R) :
    combine p y z = ∑ᶠ x, z x • y x := by rfl

open Classical in
def gather (p : ℕ) [Fact p.Prime] (f : X → Y) :
    (X → AinfC p) →ₗ[AinfC p] (Y → AinfC p) :=
  combine p (fun x => Pi.single (f x) 1)

/-- Pullback along a symbol change. -/
def pull (r : Reading p Y) (f : X → Y) : Reading p X :=
  r.comap (gather p f)

/-- Scalar cut by depth. Supremum from the right to align with real shifts. -/
@[no_expose]
def slice (p : ℕ) [Fact p.Prime] {T : Type} [CommRing T] [Algebra (AinfC p) T]
    (x : T) (d : ℝ) : Ideal T :=
  ⨆ (r : ℚ), ⨆ (_ : d ≤ r * Real.log p), boxSlice p x r

theorem slice_def (p : ℕ) [Fact p.Prime] {T : Type} [CommRing T] [Algebra (AinfC p) T]
    (x : T) (d : ℝ) :
    slice p x d = ⨆ (r : ℚ), ⨆ (_ : d ≤ r * Real.log p), boxSlice p x r := by rfl

/-- Digit reading. -/
def digit (k : ℕ) (y : X → R) : Reading p X where
  ball d := Submodule.comap (combine p y) (slice p ((p : R) ^ k) d)
  weight := k

/-- Branch reading for a number field. -/
def branch {K : Type} [Field K] (σ : K →+* Cp p)
    (m : ℕ) (y : X → AinfOrder p K) : Reading p X where
  ball d := Submodule.comap (combine p y)
    ((slice p ((AinfOrder.branch p σ 0) ^ m) d).restrictScalars R)
  weight := m

@[no_expose]
def xi (p : ℕ) [Fact p.Prime] : AinfC p :=
  p - boxBracket p 1

theorem xi_def (p : ℕ) [Fact p.Prime] :
    xi p = p - boxBracket p 1 := by rfl

/-- A scalar lift for untilt values. -/
opaque liftData (p : ℕ) [Fact p.Prime] (x : unitBall (Cp p)) :
    {a : AinfC p // (∃ b, Ainf.theta p (Cp p) b = x) → Ainf.theta p (Cp p) a = x} :=
  ⟨Classical.epsilon (fun b => Ainf.theta p (Cp p) b = x),
   fun h => Classical.epsilon_spec h⟩

def lift (p : ℕ) [Fact p.Prime] (x : unitBall (Cp p)) : AinfC p :=
  (liftData p x).val

/-- Order-one (untilt) reading. -/
def physical (y : X → unitBall (Cp p)) : Reading p X where
  ball d := Submodule.comap (combine p (lift p ∘ y)) (slice p (xi p) d)
  weight := 1

/-- Specification of a digit reading by letter values. -/
structure DigitRow (p : ℕ) [Fact p.Prime] (X : Type) where
  k : ℕ
  y : X → AinfC p

abbrev DigitRow.reading (row : DigitRow p X) : Reading p X :=
  digit row.k row.y

structure Valid (r : Reading p X) : Prop where
  /-- Modeled by a finite list of digit readings up to any depth cap. -/
  model (cap : ℝ) : ∃ rs : List (DigitRow p X), ∀ d ≤ cap,
    r.ball d = ⨅ row ∈ rs, row.reading.ball d
  weight_nonneg : 0 ≤ r.weight
  bound (d e : ℝ) :
    boxOut p (r.ball d) (r.ball e) ≤
      ENNReal.ofReal r.weight * (ENNReal.ofReal e - ENNReal.ofReal d)

end Reading
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

