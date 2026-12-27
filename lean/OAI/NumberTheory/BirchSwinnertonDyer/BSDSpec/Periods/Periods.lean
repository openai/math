module
public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.RingTheory.RingHom.Smooth


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods
open scoped ContDiff TensorProduct

/-! ### Concrete integrals -/

abbrev Box (n : ℕ) := Fin n → unitInterval

variable {A : Type} [CommRing A] {n : ℕ}

/-- Locus `X` of complex points of a smooth affine over algebraic numbers,
for a given embedding. (`RingHom.Smooth` includes finite presentation.) -/
def Affine (X : Set (A →+* ℂ)) : Prop :=
  ∃ (i : AlgebraicClosure ℚ →+* A) (s : AlgebraicClosure ℚ →+* ℂ),
    i.Smooth ∧ X = {x | x.comp i = s}

/-- Formal sum of terms `f₀ df₁ ⋯ dfₙ`. -/
abbrev Form (A : Type) (n : ℕ) := List (Fin (n + 1) → A)

/-- Closed regular form. Test vanishing of its differential at all points
(all embeddings) on all tangents (dual-number points at that point). -/
def Closed (w : Form A n) : Prop :=
  ∀ (x : A →+* ℂ) (v : Fin (n + 1) → A →+* DualNumber ℂ),
    (∀ j a, (v j a).fst = x a) →
    (w.map fun f => (Matrix.of fun i j => (v j (f i)).snd).det).sum = 0

/-- Smooth cube in X, given by its extension to real n-space.
Use evaluation at all a ∈ A as coordinates. -/
structure Cube (X : Set (A →+* ℂ)) (n : ℕ) where
  σ : (Fin n → ℝ) → X
  smooth : ∃ U, IsOpen U ∧ Set.Icc 0 1 ⊆ U ∧
    ∀ x ∈ U, ∀ a : A, ContDiffAt ℝ ∞ (fun y => (σ y).val a) x

variable {X : Set (A →+* ℂ)}

def Cube.map (c : Cube X n) : Box n → X :=
  fun x => c.σ (fun i => x i)

/-- Integral over the unit cube. -/
def Cube.integral (c : Cube X n) (w : Form A n) : ℂ :=
  ∫ x in Set.Icc (0 : Fin n → ℝ) 1,
    (w.map fun f =>
      (c.σ x).val (f 0) * (Matrix.of fun (i j : Fin n) =>
        fderiv ℝ (fun y => (c.σ y).val (f i.succ)) x (Pi.single j 1)).det).sum

/-- Function on cubes vanishing on degeneracies (= cubes independent of a coordinate). -/
def Normalized {Y : Type} (u : (Box n → Y) → ℤ) : Prop :=
  ∀ f i, (∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) → u f = 0

/-- Evaluate on the boundary of a cube. -/
def coboundary {Y : Type} (u : (Box n → Y) → ℤ) (f : Box (n + 1) → Y) : ℤ :=
  ∑ i : Fin (n + 1), (-1) ^ i.val *
    (u (fun x => f (i.insertNth 1 x)) - u (fun x => f (i.insertNth 0 x)))

/-- Cycle: zero boundary in the free abelian group on cubes, modulo degeneracies.
Test by all integer-valued functions. -/
def IsCycle : {n : ℕ} → List (ℤ × Cube X n) → Prop
  | 0, _ => True
  | n+1, s => ∀ u : (Box n → X) → ℤ, Normalized u →
    (s.map fun (k,c) => k * coboundary u c.map).sum = (0 : ℤ)

abbrev Cycle (X : Set (A →+* ℂ)) (n : ℕ) :=
  {s : List (ℤ × Cube X n) // IsCycle s}

def integral (s : Cycle X n) (w : {w : Form A n // Closed w}) : ℂ :=
  (s.val.map fun (k,c) => (k : ℂ) * c.integral w.val).sum

/-! ### Comparisons

Use a rational space V (Betti) and a subset D of its complexification
(de Rham). D is in fact a form over the algebraic numbers in the cases
of interest.
-/

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Rank factorization, with rational rows, and with columns filling D. -/
def Factors (D : Set (ℂ ⊗[ℚ] V)) {I J : Type} (a : I → J → ℂ) : Prop :=
  ∃ (e : I → Module.Dual ℚ V) (v : J → ℂ ⊗[ℚ] V),
    (∀ i j, (e i).baseChange ℂ (v j) = a i j) ∧ Set.range v = D ∧
    (∀ x, (∀ i, e i x = 0) → x = 0) ∧ Submodule.span ℂ D = ⊤

/-- Comparison of H^n of a smooth affine, characterized by its integrals.
Thus also applicable to smooth quasi-projectives, via Jouanolou. -/
def Presented (D : Set (ℂ ⊗[ℚ] V)) (n : ℕ) : Prop :=
  Module.Finite ℚ V ∧
  ∃ (A : Type) (_ : CommRing A) (X : Set (A →+* ℂ)),
    Affine X ∧ Factors D (integral (X := X) (n := n))

def Period (D : Set (ℂ ⊗[ℚ] V)) (z : ℂ) : Prop :=
  ∃ (e : Module.Dual ℚ V), ∃ v ∈ D, e.baseChange ℂ v = z

def tau : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- A rational pairing, nondegenerate on the left, taking de Rham values
in the line through (2πi)^d over the algebraic numbers. -/
def Paired (D : Set (ℂ ⊗[ℚ] V))
    {W : Type} [AddCommGroup W] [Module ℚ W] (D' : Set (ℂ ⊗[ℚ] W)) (d : ℕ) : Prop :=
  ∃ h : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ ⊗[ℚ] W →ₗ[ℂ] ℂ,
    (∀ x y, ∃ q : ℚ, h (1 ⊗ₜ x) (1 ⊗ₜ y) = q) ∧
    (∀ x, (∀ y, h x y = 0) → x = 0) ∧
    (∀ x ∈ D, ∀ y ∈ D', ∃ a : ℂ, IsAlgebraic ℚ a ∧ h x y = tau ^ d * a)

/-- Purity certificate, as in Poincaré duality. -/
def Certified (D : Set (ℂ ⊗[ℚ] V)) (n : ℕ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (D' : Set (ℂ ⊗[ℚ] W)) (n' d : ℕ),
    Presented D' n' ∧ n + n' = 2 * d ∧ Paired D D' d

/-- A comparison subobject: rational subspace whose complexification
is spanned by its intersection with D. -/
def Subcomparison (D : Set (ℂ ⊗[ℚ] V)) (P : Submodule ℚ V) : Prop :=
  P.baseChange ℂ ≤ Submodule.span ℂ (D ∩ (P.baseChange ℂ : Set (ℂ ⊗[ℚ] V)))

/-- Step of extension by copies of a Tate comparison: modulo P,
D contains the rational space Q times a power of 2πi. -/
def Step (D : Set (ℂ ⊗[ℚ] V)) (P Q : Submodule ℚ V) : Prop :=
  P ≤ Q ∧ ∃ m : ℤ, ∀ x ∈ Q, ∃ v ∈ D, v - (tau ^ m) ⊗ₜ x ∈ P.baseChange ℂ

/-- Period of a subquotient Q/P admitting a filtration with Tate steps. -/
def TatePeriod (D : Set (ℂ ⊗[ℚ] V)) (z : ℂ) : Prop :=
  ∃ P Q : Submodule ℚ V, Subcomparison D P ∧ Relation.ReflTransGen (Step D) P Q ∧
    ∃ e : Module.Dual ℚ V, P ≤ LinearMap.ker e ∧
      ∃ v ∈ D, v ∈ Q.baseChange ℂ ∧ e.baseChange ℂ v = z

/-! ### Field -/

/-- Field for comparing higher elliptic values at integers m ≥ b, where b ≥ 2.

Generated over algebraic numbers by π and by the following smooth affine periods:
* all periods of degree n ≤ 2b − 2;
* periods in arbitrary degree if there is a purity certificate;
* and Tate-filtered subquotient periods in arbitrary degree. -/
def field (b : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    {z | IsAlgebraic ℚ z ∨ z = Real.pi ∨
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V)
          (D : Set (ℂ ⊗[ℚ] V)) (n : ℕ),
        Presented D n ∧ ((Period D z ∧ (n ≤ 2*b - 2 ∨ Certified D n)) ∨ TatePeriod D z)}

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods
