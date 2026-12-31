module

public import OAI.NumberTheory.Langlands.SplitBook.SplitEq
public import Mathlib.Data.Matrix.Basic

/-!
# Column readings

Convenience `SplitBook.cpos`, `SplitBook.cneg` for rectangular matrices.
These read exactly the same directions as an idempotent reading,
also when using different parametrizations of the same image.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {R I A B : Type*} [Ring R] [Fintype I] [Fintype A] [Fintype B]

/-- Regular (in the sense of von Neumann), for rectangular matrices. -/
def CReg (x : Matrix I A R) : Prop := ∃ y : Matrix A I R, x * y * x = x

/-- Arbitrary partial inverse; only used on regular matrices. -/
def crev (x : Matrix I A R) : Matrix A I R :=
  Classical.epsilon (fun y => x * y * x = x)

theorem CReg.rev_eq {x : Matrix I A R} (h : CReg x) : x * crev x * x = x :=
  Classical.epsilon_spec (p := fun y : Matrix A I R => x * y * x = x) h

theorem idem_of_mul_mul {x : Matrix I A R} {y : Matrix A I R}
    (h : x * y * x = x) : IsIdempotentElem (x * y) := by
  unfold IsIdempotentElem
  rw [← Matrix.mul_assoc, h]

theorem idem_of_mul_mul' {x : Matrix I A R} {y : Matrix A I R}
    (h : x * y * x = x) : IsIdempotentElem (y * x) := by
  unfold IsIdempotentElem
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc x, h]

namespace SplitBook

variable {S : Type*}

section
variable [Dist S] [Zero S]

/-- Positive reading, for a matrix mapping into the ambient axes. -/
def cpos (P : SplitBook (Matrix I I R) S) (x : Matrix I A R) : S :=
  P.pos (x * crev x)

/-- Negative reading, for a matrix mapping out of the ambient axes. -/
def cneg (P : SplitBook (Matrix I I R) S) (x : Matrix A I R) : S :=
  P.neg (crev x * x)

end

variable [MetricSpace S] [Zero S]

private theorem vreg_of {x : Matrix I I R} (h : IsIdempotentElem x) :
    VReg x := ⟨x, by rw [h, h]⟩

private theorem cpos_aux {x : Matrix I A R} {p : Matrix A I R} (hx : x * p * x = x)
    {y : Matrix I B R} (q : Matrix B I R) (h : ∃ t : Matrix A B R, x * t = y) :
    ∃ t, x * p * t = y * q := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨x * t * q, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hx]⟩

private theorem cneg_aux {x : Matrix A I R} {p : Matrix I A R} (hx : x * p * x = x)
    {y : Matrix B I R} (q : Matrix I B R) (h : ∃ t : Matrix B A R, t * x = y) :
    ∃ t, t * (p * x) = q * y := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨q * (t * x), by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc x, hx]⟩

variable (P : SplitBook (Matrix I I R) S)

theorem cpos_eq_of_mul {x : Matrix I A R} {y : Matrix I B R} (hx : CReg x) (hy : CReg y)
    (hxy : ∃ t : Matrix A B R, x * t = y) (hyx : ∃ t : Matrix B A R, y * t = x) :
    P.cpos x = P.cpos y :=
  P.pos_eq_of_mul (vreg_of (idem_of_mul_mul hx.rev_eq)) (vreg_of (idem_of_mul_mul hy.rev_eq))
    (cpos_aux hx.rev_eq _ hxy) (cpos_aux hy.rev_eq _ hyx)

theorem cneg_eq_of_mul {x : Matrix A I R} {y : Matrix B I R} (hx : CReg x) (hy : CReg y)
    (hxy : ∃ t : Matrix B A R, t * x = y) (hyx : ∃ t : Matrix A B R, t * y = x) :
    P.cneg x = P.cneg y :=
  P.neg_eq_of_mul (vreg_of (idem_of_mul_mul' hx.rev_eq)) (vreg_of (idem_of_mul_mul' hy.rev_eq))
    (cneg_aux hx.rev_eq _ hxy) (cneg_aux hy.rev_eq _ hyx)

theorem cpos_square {x : Matrix I I R} (hx : CReg x) : P.cpos x = P.pos x :=
  P.pos_eq_of_mul (vreg_of (idem_of_mul_mul hx.rev_eq)) hx ⟨x, hx.rev_eq⟩ ⟨_, rfl⟩

theorem cneg_square {x : Matrix I I R} (hx : CReg x) : P.cneg x = P.neg x :=
  P.neg_eq_of_mul (vreg_of (idem_of_mul_mul' hx.rev_eq)) hx
    ⟨x, by rw [← Matrix.mul_assoc, hx.rev_eq]⟩ ⟨_, rfl⟩

/-- Compute using any partial inverse. -/
theorem cpos_eq {x : Matrix I A R} {p : Matrix A I R} (h : x * p * x = x) :
    P.cpos x = P.pos (x * p) := by
  have hv : CReg (x * p) := vreg_of (idem_of_mul_mul h)
  rw [← P.cpos_square hv]
  exact P.cpos_eq_of_mul ⟨_, h⟩ hv ⟨p, rfl⟩ ⟨x, h⟩

theorem cneg_eq {x : Matrix A I R} {p : Matrix I A R} (h : x * p * x = x) :
    P.cneg x = P.neg (p * x) := by
  have hv : CReg (p * x) := vreg_of (idem_of_mul_mul' h)
  rw [← P.cneg_square hv]
  exact P.cneg_eq_of_mul ⟨_, h⟩ hv ⟨p, rfl⟩ ⟨x, by rw [← Matrix.mul_assoc, h]⟩

theorem cpos_split [DecidableEq A] {x : Matrix I A R} {p : Matrix A I R} (h : p * x = 1) :
    P.cpos x = P.pos (x * p) :=
  P.cpos_eq (by rw [Matrix.mul_assoc, h, Matrix.mul_one])

theorem cneg_split [DecidableEq A] {x : Matrix A I R} {p : Matrix I A R} (h : x * p = 1) :
    P.cneg x = P.neg (p * x) :=
  P.cneg_eq (by rw [h, Matrix.one_mul])

end SplitBook

end OAI.NumberTheory.Langlands
