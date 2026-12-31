module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Matrix operations in the zoom field

See `Base.Fair` for matrix operations on line derivatives, holomorphic
functions and prices. Here are a few more rules (suffix `M`) and
an API for casting matrices to complex scalars.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Filter
open scoped Matrix

variable [Zoom]

variable {X A l m n : Type}

/-! ## Line derivatives -/

section
variable [Add X] [SMul K X] {x v : X}

section
variable [Sub A] [SMul K A] [Prices A] {f : X → Matrix m n A} {a : Matrix m n A}

theorem HasDifZ.rowM (h : HasDifZ f x v a) (i : m) :
    HasDifZ (fun y => f y i) x v (a i) :=
  HasDifZ.apply (a := (show m → n → A from a)) h i

end

section
variable [Ring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [Prices A] [PriceGroup A] [PriceFinite A] [PriceSMul K A] [PriceMul A]

theorem HasDifZ.vecMulVecM [Finite m] [Finite n] {f : X → m → A} {g : X → n → A} {a b}
    (h : HasDifZ f x v a) (k : HasDifZ g x v b) :
    HasDifZ (fun y => Matrix.vecMulVec (f y) (g y)) x v
      (Matrix.vecMulVec a (g x) + Matrix.vecMulVec (f x) b) :=
  hasDifZ_matrix_iffZ.mpr fun i j => (h.apply i).mul (k.apply j)

end

section
variable [CommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [Prices A] [PriceGroup A] [PriceFinite A] [PriceSMul K A] [PriceMul A]
  [DecidableEq n]

variable [Fintype n] {f : X → Matrix n n A} {a : Matrix n n A}

theorem HasDifZ.detM' (h : HasDifZ f x v a) {u} (hu : f x * u = 1) :
    HasDifZ (fun y => (f y).det) x v ((f x).det * (u * a).trace) := by
  have e : (f x).adjugate = (f x).det • u := by
    rw [← mul_one (f x).adjugate, ← hu, ← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  refine h.detZ.congr_value ?_
  rw [e, smul_mul_assoc, Matrix.trace_smul]; rfl
end

end

section
variable [AddCommGroup X] [Module K X] {x v : X} [Prices X]
  [PriceGroup X] [PriceSMul K X] [PriceFinite X]
  [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem HasDifZ.isSymmM [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    {f : X → Matrix n n A} {a} (h : HasDifZ f x v a)
    (he : ∀ᶠ y in nhdsZ x, (f y).IsSymm) : a.IsSymm :=
  ((h.transposeZ.congr he).difZ.symm.trans h.difZ)

theorem HasDifZ.inv_ruleM [CommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Prices A] [PriceGroup A] [PriceFinite A] [PriceSMul K A] [PriceMul A]
    {f g : X → Matrix n n A} {a b}
    (h : HasDifZ f x v a) (k : HasDifZ g x v b)
    (he : ∀ᶠ y in nhdsZ x, f y * g y = 1) :
    b = -(g x * a * g x) := by
  have e := ((h.matMulZ k).congr (g := fun _ => 1) he).difZ
  rw [difZ_const] at e
  have e' := congrArg (g x * ·) e.symm
  have hx := of_eventually_nhdsZ he
  rw [mul_add, ← mul_assoc, ← mul_assoc _ (f x), mul_eq_one_comm.mp hx, one_mul,
    mul_zero] at e'
  exact eq_neg_of_add_eq_zero_right e'

end

/-! ## Arc rules -/

section
variable [Arcs X] {S : Set X} [Arcs A]

variable [Ring A] [Module K A] [Prices A] [Cart A]
  [IsScalarTower K A A] [SMulCommClass K A A]

theorem Hol.vecMulVecM {f : X → m → A} {g : X → n → A}
    (h : Hol f S) (k : Hol g S) :
    Hol (fun y => Matrix.vecMulVec (f y) (g y)) S :=
  hol_matrix_iffZ.mpr fun i j => (h.apply i).mul (k.apply j)

end

section
variable [Sub X] [Prices X] [Arcs X] {x : X} [Arcs A]

variable [Ring A] [Module K A] [Prices A] [Cart A]
  [IsScalarTower K A A] [SMulCommClass K A A]

theorem HolAt.vecMulVecM {f : X → m → A} {g : X → n → A}
    (h : HolAt f x) (k : HolAt g x) :
    HolAt (fun y => Matrix.vecMulVec (f y) (g y)) x :=
  holAt_iff.mpr (h.discs.mp (k.discs.mono fun _ k h => h.vecMulVecM k))

end

/-! ## Casting vectors and matrices from `K` to `KC` -/

namespace KC

def cvec (v : m → K) : m → KC := fun i => v i
def cmat (M : Matrix m n K) : Matrix m n KC := M.map ofK

@[simp] theorem cvec_apply (v : m → K) (i : m) : cvec v i = v i := rfl
@[simp] theorem cmat_apply (M : Matrix m n K) (i : m) (j : n) : cmat M i j = M i j := rfl

theorem cvec_injective : Function.Injective (cvec (m := m)) :=
  fun _ _ h => funext fun i => ofK_injective (congrFun h i)

theorem cmat_injective : Function.Injective (cmat (m := m) (n := n)) := by
  intro M N h
  ext i j : 1
  apply ofK_injective
  rw [← cmat_apply, h, cmat_apply]

@[simp] theorem cvec_zero : cvec (m := m) 0 = 0 :=
  funext fun _ => ofK_zero

@[simp] theorem cvec_add (v w : m → K) : cvec (v + w) = cvec v + cvec w :=
  funext fun _ => ofK_add ..

@[simp] theorem cvec_sub (v w : m → K) : cvec (v - w) = cvec v - cvec w :=
  funext fun _ => ofK_sub ..

@[simp] theorem cvec_neg (v : m → K) : cvec (-v) = -cvec v :=
  funext fun _ => ofK_neg ..

@[simp] theorem cvec_smul (c : K) (v : m → K) : cvec (c • v) = ofK c • cvec v :=
  funext fun _ => ofK_mul ..

variable (M N : Matrix m n K)

@[simp] theorem cmat_zero : cmat (0 : Matrix m n K) = 0 :=
  Matrix.ext fun _ _ => ofK_zero

@[simp] theorem cmat_add : cmat (M + N) = cmat M + cmat N :=
  Matrix.ext fun _ _ => ofK_add ..

@[simp] theorem cmat_sub : cmat (M - N) = cmat M - cmat N :=
  Matrix.ext fun _ _ => ofK_sub ..

@[simp] theorem cmat_neg : cmat (-M) = -cmat M :=
  Matrix.ext fun _ _ => ofK_neg ..

@[simp] theorem cmat_smul (c : K) : cmat (c • M) = ofK c • cmat M :=
  Matrix.ext fun _ _ => ofK_mul ..

@[simp] theorem cmat_transpose : cmat Mᵀ = (cmat M)ᵀ := rfl

theorem c_dotProduct [Fintype m] (v w : m → K) :
    ofK (v ⬝ᵥ w) = cvec v ⬝ᵥ cvec w := by simp [dotProduct, ofK_sum]

@[simp] theorem cvec_mulVec [Fintype n] (v : n → K) :
    cvec (M *ᵥ v) = cmat M *ᵥ cvec v :=
  funext fun i => c_dotProduct (M i) v

@[simp] theorem cvec_vecMul [Fintype m] (v : m → K) :
    cvec (v ᵥ* M) = cvec v ᵥ* cmat M :=
  funext fun j => c_dotProduct v (Mᵀ j)

@[simp] theorem cmat_vecMulVec (v : m → K) (w : n → K) :
    cmat (Matrix.vecMulVec v w) = Matrix.vecMulVec (cvec v) (cvec w) :=
  Matrix.ext fun _ _ => ofK_mul ..

@[simp] theorem cmat_mul [Fintype n] (P : Matrix n l K) :
    cmat (M * P) = cmat M * cmat P :=
  Matrix.ext fun i j => c_dotProduct (M i) (Pᵀ j)

@[simp] theorem cmat_one [DecidableEq n] : cmat (1 : Matrix n n K) = 1 := by
  ext i j : 1
  simp only [cmat_apply, Matrix.one_apply]
  split <;> simp

variable [DecidableEq n] [Fintype n] (M : Matrix n n K)

theorem c_det : ofK M.det = (cmat M).det :=
  (algebraMap K KC).map_det M

@[simp] theorem cmat_adjugate : cmat M.adjugate = (cmat M).adjugate :=
  (algebraMap K KC).map_adjugate M

@[simp] theorem cmat_inv : cmat M⁻¹ = (cmat M)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, cmat_smul, cmat_adjugate, ofK_inv, c_det]

end KC

open KC

theorem price_cmat_iff {M : Matrix m n K} {p : ℝ} : Price p (cmat M) ↔ Price p M := by
  simp only [price_matrix_iff, cmat_apply, price_ofK_iff]

theorem price_cvec_iff {v : m → K} {p : ℝ} : Price p (cvec v) ↔ Price p v := by
  simp only [price_pi_iff, cvec_apply, price_ofK_iff]

theorem Price.cmat {M : Matrix m n K} {p : ℝ} (h : Price p M) : Price p (KC.cmat M) :=
  price_cmat_iff.mpr h

theorem Price.cvec {v : m → K} {p : ℝ} (h : Price p v) : Price p (KC.cvec v) :=
  price_cvec_iff.mpr h

section
variable [Arcs X] {f : X → Matrix m n K} {g : X → m → K} {S : Set X}

theorem Hol.cmat (h : Hol f S) : Hol (fun x => KC.cmat (f x)) S :=
  hol_matrix_iffZ.mpr fun i j _ ha hs => (h.entryZ i j ha hs).ofK

theorem Hol.cvec (h : Hol g S) : Hol (fun x => KC.cvec (g x)) S :=
  hol_pi_iff.mpr fun i _ ha hs => (h.apply i ha hs).ofK

variable [Sub X] [Prices X] {x : X}

theorem HolAt.cmat (h : HolAt f x) : HolAt (fun x => KC.cmat (f x)) x :=
  holAt_iff.mpr (h.discs.mono fun _ h => h.cmat)

theorem HolAt.cvec (h : HolAt g x) : HolAt (fun x => KC.cvec (g x)) x :=
  holAt_iff.mpr (h.discs.mono fun _ h => h.cvec)
end

variable [Add X] [SMul K X] {x v : X}

theorem HasDifZ.cmat [Finite m] [Finite n] {f : X → Matrix m n K} {a}
    (h : HasDifZ f x v a) : HasDifZ (fun y => KC.cmat (f y)) x v (KC.cmat a) :=
  hasDifZ_matrix_iffZ.mpr fun i j => (h.entryZ i j).linear (Algebra.linearMap K KC)

theorem HasDifZ.cvec [Finite m] {f : X → m → K} {a}
    (h : HasDifZ f x v a) : HasDifZ (fun y => KC.cvec (f y)) x v (KC.cvec a) :=
  hasDifZ_pi_iff.mpr fun i => (h.apply i).linear (Algebra.linearMap K KC)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
