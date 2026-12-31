module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Elliptic widths

Basic definitions used on the division tower (Paper 2).
A `Width d` is a Hermitian matrix over the Gaussian rationals,
where `d : Type` indexes the marks.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open scoped ComplexOrder
open Matrix

noncomputable section

/-- Gaussian rational. -/
abbrev GaussRat : Type := QuadraticAlgebra ℚ (-1) 0

namespace GaussRat
open scoped QuadraticAlgebra

instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨by simpa using fun r ↦ (show (-1 : ℚ) < r ^ 2 from lt_of_lt_of_le (by decide) (sq_nonneg r)).ne'⟩

instance : Countable GaussRat :=
  (QuadraticAlgebra.equivProd _ _).injective.countable

def I : GaussRat := QuadraticAlgebra.omega

@[simp] lemma I_re : I.re = 0 := rfl
@[simp] lemma I_im : I.im = 1 := rfl

@[simp] lemma I_mul_I : I * I = -1 := by ext <;> simp

/-- Complex embedding, fixing the imaginary unit. -/
def toComplex : GaussRat →+* ℂ :=
  (QuadraticAlgebra.lift ⟨Complex.I, by simp⟩).toRingHom

lemma toComplex_apply (z : GaussRat) :
    toComplex z = z.re + z.im * Complex.I := by
  change z.re • (1 : ℂ) + z.im • Complex.I = _
  simp [Rat.smul_def]

@[simp] lemma toComplex_I : toComplex I = Complex.I := by simp [toComplex_apply]

@[simp] lemma re_toComplex (z : GaussRat) : (toComplex z).re = z.re := by simp [toComplex_apply]
@[simp] lemma im_toComplex (z : GaussRat) : (toComplex z).im = z.im := by simp [toComplex_apply]

@[simp] lemma toComplex_star (z : GaussRat) : toComplex (star z) = star (toComplex z) := by
  apply Complex.ext <;> simp

/-- Inclusion of the Gaussian integers. -/
def ofInt : GaussianInt →+* GaussRat :=
  Zsqrtd.lift ⟨I, by simp⟩

@[simp] lemma re_ofInt (z : GaussianInt) : (ofInt z).re = z.re := by
  change ((z.re : GaussRat) + z.im * I).re = _
  simp

@[simp] lemma im_ofInt (z : GaussianInt) : (ofInt z).im = z.im := by
  change ((z.re : GaussRat) + z.im * I).im = _
  simp

@[simp] lemma ofInt_star (z : GaussianInt) : ofInt (star z) = star (ofInt z) := by
  ext <;> simp

lemma ofInt_injective : Function.Injective ofInt := by
  intro x y h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  ext
  · simpa using hre
  · simpa using him

end GaussRat

/-- Hermitian widths. -/
abbrev Width (d : Type) (K : Type := GaussRat) [CommRing K] [StarRing K] : Type :=
  selfAdjoint (Matrix d d K)

namespace Width

variable {d d' K : Type} [CommRing K] [StarRing K]

lemma hermitian (W : Width d K) : W.val.IsHermitian := W.property

/-- Width attached to a row. -/
def sq (x : d → K) : Width d K :=
  ⟨of (fun i j => star (x i) * x j), by
    apply Matrix.ext
    intro i j
    change star (star (x j) * x i) = _
    simp [mul_comm]⟩

@[simp] lemma sq_apply (x : d → K) (i j : d) :
    (sq x).val i j = star (x i) * x j := rfl

/-- Pull back a width. -/
def pull [Fintype d] (W : Width d K) (T : Matrix d d' K) : Width d' K :=
  ⟨Tᴴ * W.val * T, isHermitian_conjTranspose_mul_mul T W.hermitian⟩

/-- Block sum. -/
def sum (W : Width d K) (W' : Width d' K) : Width (d ⊕ d') K :=
  ⟨fromBlocks W.val 0 0 W'.val, W.hermitian.fromBlocks (by simp) W'.hermitian⟩

open scoped Classical

/-- Diagonal rational width. -/
def diag (x : d → ℚ) : Width d :=
  ⟨diagonal (fun i => (x i : GaussRat)), isHermitian_diagonal_of_self_adjoint _
    (show star _ = _ from funext fun _ => star_ratCast _)⟩

/-- Inclusion of Gaussian integer widths. -/
def ofInt (W : Width d GaussianInt) : Width d :=
  ⟨_, W.hermitian.map _ GaussRat.ofInt_star⟩

/-- Extension to a complex width. -/
def complex (W : Width d) : Width d ℂ :=
  ⟨_, W.hermitian.map _ GaussRat.toComplex_star⟩

/-- Positive definite. -/
def Positive (W : Width d) : Prop := W.complex.val.PosDef

/-- Positive semidefinite. -/
def Nonneg (W : Width d) : Prop := W.complex.val.PosSemidef

instance [Finite d] : Countable (Width d) :=
  Function.Injective.countable
    (f := fun (W : Width d) i j => W.val i j)
    fun _ _ h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)

instance {R : Type} [Field R] [Star R] [TrivialStar R] [Module R K] [StarModule R K]
    [FiniteDimensional R K] [Finite d] : FiniteDimensional R (Width d K) :=
  FiniteDimensional.of_injective (V₂ := Matrix d d K)
    ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩ Subtype.val_injective

end Width

end

end OAI.NumberTheory.Langlands.ED
