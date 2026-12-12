module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid

open Matrix OAI.NumberTheory.Transcendence.MatrixApprox

variable {I J : Type} (R : Type) [Semiring R]

/-- Injection of a single coordinate. -/
def pin (i : I) : Matrix I Unit R := basisMap _ (fun _ => i)

/-- Reading a single coordinate. -/
def eye (i : I) : Matrix Unit I R := (pin R i)ᵀ

variable {R}

theorem pin_apply [DecidableEq I] (i j : I) (x : Unit) :
    pin R i j x = if j = i then 1 else 0 := basisMap_apply ..

theorem eye_apply [DecidableEq I] (i : I) (x : Unit) (j : I) :
    eye R i x j = if j = i then 1 else 0 := pin_apply i j x

theorem map_pin {S : Type} [Semiring S] (f : R →+* S) (i : I) :
    (pin R i).map f = pin S i := basisMap_map ..

theorem map_eye {S : Type} [Semiring S] (f : R →+* S) (i : I) :
    (eye R i).map f = eye S i := by
  rw [eye,transpose_map,map_pin,eye]

theorem pin_mul [DecidableEq I] (i : I) (A : Matrix Unit J R) (j k) :
    (pin R i * A) j k = if j = i then A () k else 0 := by
  simp [Matrix.mul_apply,pin_apply,ite_mul]

variable [Fintype I]

theorem mul_pin (A : Matrix J I R) (i : I) (j : J) (x : Unit) :
    (A * pin R i) j x = A j i := by rw [pin,mul_basisMap]; rfl

theorem eye_mul (i : I) (A : Matrix I J R) (x : Unit) (j : J) :
    (eye R i * A) x j = A i j := by rw [eye,pin,basisMap_transpose_mul]; rfl

@[simp] theorem eye_pin (i : I) : eye R i * pin R i = 1 := by
  classical
  ext x y; simp [eye_mul,pin_apply,one_apply,Subsingleton.elim x y]

theorem eye_pin_ne {i j : I} (h : i ≠ j) : eye R i * pin R j = 0 := by
  classical
  ext; simp [eye_mul,pin_apply,h]

theorem eye_mul_pin [Fintype J] (A : Matrix J I R) (j : J) (i : I) :
    eye R j * A * pin R i = of (fun _ _ => A j i) := by
  ext; rw [mul_pin,eye_mul]; rfl

theorem sum_pin_eye [DecidableEq I] : ∑ i : I, pin R i * eye R i = 1 := by
  ext
  simp [Matrix.sum_apply,pin_mul,eye_apply,one_apply,eq_comm]

theorem basisMap_mul_pin (f : I → J) (i : I) : basisMap R f * pin R i = pin R (f i) := by
  rw [pin,← basisMap_comp]; rfl

end OAI.AlgebraicGeometry.ZilberPink.Grid
